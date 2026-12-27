import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.LinkingSeries
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Rings
import TranscendentalSyntaxMathlib.ProofNets.Cycles
import TranscendentalSyntaxMathlib.UniformPoints.StarBlockTests

/-!
# Tests of cycles over `Kar(Cfg)`: step (S5) of the converse of Theorem 8.29(3)

Paper III (Logic) at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`,
`app-proofs-configurations.tex`, in one set of symbols, in the model of `ProductModel.lean`: step
(S5), Lemma J, "Read every atom as `P_f`. For a block `b` with `n_*(b)` negative leaves, let
`J_b := e^{n_*(b) - 1} e^{σ_b}`, where `σ_b` is the one clause with a literal of the opposite sign
at each leaf of `b` [...] For a linking `π`, `J_S ∘ e^π = ∏_C e^{-χ_C} ∑_n (n!)^{-χ_C}` [...] A
tree gives `e^{-1} e = 1`, and a component with a cycle gives `∞`. So `J_S ∘ e^π = [ ]` forces
`π` to be a mix net."

* **Stars** (`starWeight`, `starSeries`, `starSeries_comm`, `hasLiteral_starSeries`,
  `expect_freeSeries_mul_starSeries`): the star on two leaves `a` and `a'` of the signs `t` and
  `t'` is the clause `[a^{-t}(y), a'^{-t'}(y)]`, with the signs of tests, exponentiated, with the
  weight `e w_{-t} w_{-t'}`. Executing `a` beside the free point at `a` and the star gives the
  free test at `a'`: the lone literal merges with the clause
  (`CfgSeries.expect_exp_literal_mul_exp_pair`), and the weights multiply to `w_{-t'}`.
* **Star tests** (`starTests`): every atom read as `P_f`, in the interpretation by free types,
  which is one of the interpretations of Definition 8.17 at every focus that accepts `[ ]`
  (`freeInterpretation`, `freeInterpretation_mem`), the free tests of the leaves of a block, or a
  star on two of its leaves beside the free tests of the others, are block tests
  (`UniformPoints.SlackInterpretation.starBlockTests`), so that Lemma BT applies to them.
* **The test of a cycle** (`cycleBlockTest`, `cycleBlockTest_mem`, `sum_cycleBlockTest_mem`): at
  the switching of cycle data (`TranscendentalSyntax.ProofNets.CycleData`), the star on the two
  cycle leaves `ι_i` and `o_i` of each block `b_i` of the cycle, beside the free tests of its
  other leaves, and the free tests of the leaves of every other block. By (B3) of Lemma BT
  (`UniformPoints.SlackInterpretation.BlockTests.meet_sum`), a point of the par of the sequent
  meets it in an accepted outcome. The trap of `UniformPoints/Traps.lean` tests the two cycle
  leaves of each block in the same way, for shift systems.
* **The lower bound** (`ringPart`, `exists_smul_ringPart_le`, `prod_ringPart`, `wire_eq_exp_pair`,
  `prod_ite_wire`, `exists_smul_ringSeries_le`): `e^π` times the test of a cycle of `π` is at
  least a positive multiple of the ring of the cycle (`CfgSeries.ringSeries`), the clauses of the
  stars and the wires of the pairs of the cycle, as every free test is at least a positive
  multiple of `[ ]` and every other wire at least `[ ]`. Executing the leaves then gives the
  weight `∞` at `[ ]` (`CfgSeries.expect_apply_one_eq_top`).
* **Step (S5)** (`linksAcyclic_of_uniform`, `exists_isMixNet_of_uniform`): at every focus that
  accepts `[ ]` and accepts no outcome of weight `∞` at `[ ]`, the linking of a uniform point of
  `G, Γ` with distinct leaves (step (S4), `exists_eq_prod_wire_of_uniform`) is acyclic at every
  switching of the par of the sequent, so the point is `e^π` for a mix net `π`. The paper's focus
  `=[ ]` meets these hypotheses (`eq_one_meets_focus_hypotheses`), which gives the step at `=[ ]`
  (`exists_isMixNet_of_uniform_eq_one`).

Three differences from the paper's proof: (i) the tests are stars on the two cycle leaves of each
block of one cycle, with the free tests elsewhere, instead of `J_b` on whole blocks; (ii) the
composite is bounded below on one cycle, instead of computed exactly as a product over the
components, and no Euler characteristic enters; (iii) the focus is any that accepts `[ ]` and
accepts no outcome of weight `∞` at `[ ]`, the paper's `=[ ]` among them. The conclusion, a mix
net, is the paper's; the paper's `J_b` and its exact formula are not in Lean. The declarations
are in the namespace `CfgMixNets` of the converse of Theorem 8.29(3).

Package declarations used: `exists_eq_prod_wire_of_uniform` (from
`Lists/AtOne/Cfg/Logic/LinkingSeries.lean`); `freeInterpretation`, `freeSeries`, `freeWeight`,
`freeWeight_ne_zero`, `freeWeight_mul_freeWeight_flip`, `expScalar_one_ne_zero`,
`expect_freeSeries_mul_freeSeries_flip`, `leafPoints_freeInterpretation`,
`leafTests_freeInterpretation`, `mem_seqPoints_freeInterpretation` (from
`Lists/AtOne/Cfg/Logic/FreeLiteralTypes.lean`); `CfgSeries.slackInterpretations`,
`CfgSeries.wire_eq_exp_neg` (from `Lists/AtOne/Cfg/Logic/SlackInterpretations.lean`);
`CfgSeries.wire`, `CfgSeries.HasLiteral` (from `Lists/AtOne/Cfg/Logic/ProductModel.lean`);
`CfgRings.pairConfiguration`, `CfgRings.pairConfiguration_comm`, `CfgSeries.ringSeries`,
`CfgSeries.supportedOn_heads_exp_pair`, `CfgSeries.expect_exp_literal_mul_exp_pair`,
`CfgSeries.expect_apply_one_eq_top` (from `Lists/AtOne/Cfg/Rings.lean`);
`CfgSeries.mul_le_mul_of_le`, `CfgSeries.smul_le_smul_of_le`, `CfgSeries.one_le_exp`,
`CfgSeries.exists_smul_mul_le_mul`, `CfgSeries.exists_smul_prod_le_prod` (from
`Lists/AtOne/Cfg/Suprema.lean`); `CfgSeries.expScalar`, `CfgSeries.expScalar_ne_top` (from
`Lists/AtOne/Cfg/Injectivity.lean`); `CfgSeries.expect`, `CfgSeries.expect_smul` (from
`Lists/AtOne/Cfg/Expectation.lean`); `CfgSeries`, `CfgSeries.single`, `CfgSeries.exp`,
`CfgSeries.one_apply_one`, `CfgSeries.smul_apply`, `CfgSeries.smul_mul'`, `CfgSeries.mul_smul'`
(from `Lists/AtOne/Cfg/Product.lean`); `UniformPoints.SlackInterpretation.starBlockTests` (from
`UniformPoints/StarBlockTests.lean`); `UniformPoints.SlackInterpretation.BlockTests`,
`UniformPoints.SlackInterpretation.BlockTests.tests`,
`UniformPoints.SlackInterpretation.BlockTests.meet_sum` (from
`UniformPoints/SlackBlockTests.lean`); `UniformPoints.SlackInterpretation.seqPoints_eq_points_par`
(from `UniformPoints/SlackSoundness.lean`); `UniformPoints.SlackInterpretation.points`,
`UniformPoints.slackUniformPoints` (from `UniformPoints/Slack.lean`); `CycleData`,
`CycleData.switching`, `CycleData.length_pos`, `CycleData.block`, `CycleData.inLeaf`,
`CycleData.outLeaf`, `CycleData.pair`, `CycleData.block_mem`, `CycleData.block_injective`,
`CycleData.inLeaf_mem`, `CycleData.outLeaf_mem`, `CycleData.inLeaf_ne_outLeaf'`,
`CycleData.pair_mem`, `CycleData.pair_injective`, `CycleData.pair_joins`,
`CycleData.injective_sum_elim`, `CycleData.exists_of_not_linksAcyclic` (from
`ProofNets/Cycles.lean`); `IsLinking`, `IsLinking.sign_fst`, `IsLinking.sign_snd`, `IsMixNet`,
`Switching.LinksAcyclic`, `Sequent.leaves`, `Sequent.DistinctLeaves` (from
`ProofNets/Linkings.lean`); `Sequent.par`, `Sequent.leaves_par`, `Sequent.distinctLeaves_par`
(from `ProofNets/ParInversion.lean`); `Formula`, `Formula.leaves`, `Formula.DistinctLeaves`,
`Switching`, `Switching.blocks`, `Switching.wellFormed`, `Switching.WellFormed.subset` (from
`ProofNets/Switchings.lean`). Core declarations used: `Sign`, `Sign.flip`, `Sign.flip_flip`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open TranscendentalSyntax.ProofNets
open UniformPoints (slackUniformPoints)
open scoped ENNReal Pointwise

universe u w

namespace CfgMixNets

variable {Sym : Type u}

open CfgRings

/-! ## Stars -/

/-- **The weight of a star** on two leaves of the signs `t` and `t'`: `e w_{-t} w_{-t'}`, where `e`
is `expScalar 1` and `w` gives the weights of the free series. -/
noncomputable def starWeight (t t' : Sign) : ℝ≥0∞ :=
  CfgSeries.expScalar 1 * freeWeight t.flip * freeWeight t'.flip

/-- The weight of a star is not `0`. -/
theorem starWeight_ne_zero (t t' : Sign) : starWeight t t' ≠ 0 :=
  mul_ne_zero (mul_ne_zero expScalar_one_ne_zero (freeWeight_ne_zero _)) (freeWeight_ne_zero _)

/-- The weight of a star does not depend on the order of its ends. -/
theorem starWeight_comm (t t' : Sign) : starWeight t t' = starWeight t' t := by
  rw [starWeight, starWeight, mul_right_comm]

/-- **The star** on the leaves `a` and `a'` of the signs `t` and `t'`: the clause
`[a^{-t}(y), a'^{-t'}(y)]`, with the signs of tests, exponentiated, with the weight
`e w_{-t} w_{-t'}`. -/
noncomputable def starSeries (a : Sym) (t : Sign) (a' : Sym) (t' : Sign) : CfgSeries Sym :=
  starWeight t t' • CfgSeries.exp (CfgSeries.single (pairConfiguration t.flip a t'.flip a') 1)

/-- The star does not depend on the order of its ends. -/
theorem starSeries_comm (a : Sym) (t : Sign) (a' : Sym) (t' : Sign) :
    starSeries a t a' t' = starSeries a' t' a t := by
  rw [starSeries, starSeries, starWeight_comm, pairConfiguration_comm]

/-- The literals of the star on `a` and `a'` are `a^{-t}` and `a'^{-t'}`. -/
theorem hasLiteral_starSeries {a a' b : Sym} {t t' r : Sign}
    (h : CfgSeries.HasLiteral (starSeries a t a' t') b r) :
    (b = a ∧ r = t.flip) ∨ (b = a' ∧ r = t'.flip) := by
  obtain ⟨E, hE, hp⟩ := h
  have hE' : CfgSeries.exp (CfgSeries.single (pairConfiguration t.flip a t'.flip a') 1) E ≠ 0 :=
    fun h0 => hE (by rw [starSeries, CfgSeries.smul_apply, h0, mul_zero])
  rcases CfgSeries.supportedOn_heads_exp_pair t.flip a t'.flip a' E hE' hp with h1 | h1
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h1)
    exact Or.inr ⟨rfl, rfl⟩

/-- **A free point meets a star in the free test of the other end**: executing `a` beside the free
series `w_t e^{[a^t(y)]}` and the star on `a` and `a' ≠ a` gives `w_{-t'} e^{[a'^{-t'}(y)]}`: the
lone literal merges with the clause (`CfgSeries.expect_exp_literal_mul_exp_pair`), and the
weights multiply to `w_t e w_{-t} w_{-t'} = w_{-t'}`. -/
theorem expect_freeSeries_mul_starSeries {a a' : Sym} (h : a' ≠ a) (t t' : Sign) :
    CfgSeries.expect {a} (freeSeries a t * starSeries a t a' t') = freeSeries a' t'.flip := by
  rw [freeSeries, starSeries, CfgSeries.smul_mul', CfgSeries.mul_smul', CfgSeries.expect_smul,
    CfgSeries.expect_smul, CfgSeries.expect_exp_literal_mul_exp_pair h, smul_smul, freeSeries]
  congr 1
  rw [starWeight, show freeWeight t * (CfgSeries.expScalar 1 * freeWeight t.flip *
      freeWeight t'.flip) = freeWeight t * freeWeight t.flip * CfgSeries.expScalar 1 *
      freeWeight t'.flip by ring, freeWeight_mul_freeWeight_flip,
    ENNReal.inv_mul_cancel expScalar_one_ne_zero (CfgSeries.expScalar_ne_top ENNReal.one_ne_top),
    one_mul]

/-! ## Star tests -/

variable [DecidableEq Sym] {Atom : Type w} {q : CfgSeries Sym → Prop}

/-- **The star tests** of the interpretation by free types on the symbols `A`: at each `B ⊆ A`,
the free tests of the leaves of `B`, or the star on two distinct leaves of `B` beside the free
tests of the other leaves of `B`. They are block tests (`starBlockTests`): the free tests meet
the points of their leaves in `[ ]`, and a free point meets a star in the free test of the other
end. -/
noncomputable def starTests (hq : q 1) (s : Sym → Sign) (o : Sym) (atom : Sym → Atom)
    (A : Finset Sym) : (freeInterpretation q hq s o atom).BlockTests :=
  (freeInterpretation q hq s o atom).starBlockTests A
    (fun l => Additive.ofMul (freeSeries l (s l).flip))
    (fun a a' => Additive.ofMul (starSeries a (s a) a' (s a')))
    (fun l _ => by rw [leafTests_freeInterpretation]; exact Set.mem_singleton _)
    (fun l _ v hv => by
      rw [leafPoints_freeInterpretation, Set.mem_singleton_iff] at hv
      subst hv
      exact congrArg Additive.ofMul (expect_freeSeries_mul_freeSeries_flip l (s l)))
    (fun a _ a' _ _ b r h => by
      rcases hasLiteral_starSeries h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp, rfl⟩
      · exact ⟨by simp, rfl⟩)
    (fun a a' => congrArg Additive.ofMul (starSeries_comm a (s a) a' (s a')))
    (fun a _ a' _ haa' v hv => by
      rw [leafPoints_freeInterpretation, Set.mem_singleton_iff] at hv
      subst hv
      exact congrArg Additive.ofMul (expect_freeSeries_mul_starSeries (Ne.symm haa') (s a) (s a')))

/-! ## The test of a cycle -/

section CycleTest

variable {F : Formula Sym} {L : Finset (Sym × Sym)}

/-- **The test of a block** at the switching of cycle data `D`: at a block `b_i` of the cycle,
the star on its two cycle leaves `ι_i` and `o_i` beside the free tests of its other leaves; at any
other block, the free tests of its leaves. -/
noncomputable def cycleBlockTest (s : Sym → Sign) (D : CycleData F L) (b : Finset Sym) :
    Additive (CfgSeries Sym) :=
  if h : ∃ i, D.block i = b then
    Additive.ofMul (starSeries (D.inLeaf h.choose) (s (D.inLeaf h.choose)) (D.outLeaf h.choose)
        (s (D.outLeaf h.choose))) +
      ∑ l ∈ (b.erase (D.inLeaf h.choose)).erase (D.outLeaf h.choose),
        Additive.ofMul (freeSeries l (s l).flip)
  else ∑ l ∈ b, Additive.ofMul (freeSeries l (s l).flip)

/-- The test of each block of the switching of cycle data is a star test of the block. -/
theorem cycleBlockTest_mem (hq : q 1) (s : Sym → Sign) (o : Sym) (atom : Sym → Atom)
    (hF : F.DistinctLeaves) (D : CycleData F L) {b : Finset Sym} (hb : b ∈ D.switching.blocks) :
    cycleBlockTest s D b ∈ (starTests hq s o atom F.leaves).tests b := by
  refine ⟨(D.switching.wellFormed hF).subset b hb, ?_⟩
  unfold cycleBlockTest
  split_ifs with h
  · refine Or.inr ⟨D.inLeaf h.choose, ?_, D.outLeaf h.choose, ?_, D.inLeaf_ne_outLeaf' _, rfl⟩
    · have h1 := D.inLeaf_mem h.choose
      rwa [h.choose_spec] at h1
    · have h1 := D.outLeaf_mem h.choose
      rwa [h.choose_spec] at h1
  · exact Or.inl rfl

/-- **The test of the cycle**, the sum of the tests of the blocks, is a sum of star tests, one at
each block. -/
theorem sum_cycleBlockTest_mem (hq : q 1) (s : Sym → Sign) (o : Sym) (atom : Sym → Atom)
    (hF : F.DistinctLeaves) (D : CycleData F L) :
    ∑ b ∈ D.switching.blocks, cycleBlockTest s D b ∈
      ∑ b ∈ D.switching.blocks, (starTests hq s o atom F.leaves).tests b :=
  Set.finsetSum_mem_finsetSum _ _ _ fun _ hb => cycleBlockTest_mem hq s o atom hF D hb

/-- **The ring part of a block**: the exponential of the clause of the star at a block of the
cycle, and `[ ]` at any other block. -/
noncomputable def ringPart (s : Sym → Sign) (D : CycleData F L) (b : Finset Sym) :
    CfgSeries Sym :=
  if h : ∃ i, D.block i = b then
    CfgSeries.exp (CfgSeries.single (pairConfiguration (s (D.inLeaf h.choose)).flip
      (D.inLeaf h.choose) (s (D.outLeaf h.choose)).flip (D.outLeaf h.choose)) 1)
  else 1

omit [DecidableEq Sym] in
/-- A finite product of free series is at least a positive multiple of `[ ]`. -/
theorem exists_smul_one_le_prod_freeSeries (B : Finset Sym) (t : Sym → Sign) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • (1 : CfgSeries Sym) ≤ ∏ l ∈ B, freeSeries l (t l) := by
  obtain ⟨c, hc, hle⟩ := CfgSeries.exists_smul_prod_le_prod B (X := fun _ => (1 : CfgSeries Sym))
    fun l _ => ⟨freeWeight (t l), freeWeight_ne_zero _,
      CfgSeries.smul_le_smul_of_le _ (CfgSeries.one_le_exp _)⟩
  rw [Finset.prod_const_one] at hle
  exact ⟨c, hc, hle⟩

/-- The test of a block is at least a positive multiple of its ring part. -/
theorem exists_smul_ringPart_le (s : Sym → Sign) (D : CycleData F L) (b : Finset Sym) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • ringPart s D b ≤ Additive.toMul (cycleBlockTest s D b) := by
  unfold ringPart cycleBlockTest
  split_ifs with h
  · rw [toMul_add, toMul_sum]
    simp only [toMul_ofMul]
    obtain ⟨c, hc, hle⟩ := exists_smul_one_le_prod_freeSeries
      ((b.erase (D.inLeaf h.choose)).erase (D.outLeaf h.choose)) fun l => (s l).flip
    refine ⟨starWeight (s (D.inLeaf h.choose)) (s (D.outLeaf h.choose)) * c,
      mul_ne_zero (starWeight_ne_zero _ _) hc, ?_⟩
    rw [starSeries]
    calc _ = (starWeight _ _ • CfgSeries.exp _) * (c • (1 : CfgSeries Sym)) := by
          rw [smul_mul_smul_comm, mul_one]
      _ ≤ _ := CfgSeries.mul_le_mul_of_le le_rfl hle
  · rw [toMul_sum]
    simp only [toMul_ofMul]
    exact exists_smul_one_le_prod_freeSeries _ _

/-- The ring parts of the blocks multiply to the exponentials of the clauses of the stars of the
cycle. -/
theorem prod_ringPart (s : Sym → Sign) (D : CycleData F L) :
    ∏ b ∈ D.switching.blocks, ringPart s D b =
      ∏ i, CfgSeries.exp (CfgSeries.single (pairConfiguration (s (D.inLeaf i)).flip (D.inLeaf i)
        (s (D.outLeaf i)).flip (D.outLeaf i)) 1) := by
  classical
  rw [← Finset.prod_subset (s₁ := Finset.univ.image D.block) (fun b hb => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
      exact D.block_mem i)
    (fun b _ hb => by
      unfold ringPart
      split_ifs with h
      · exact absurd (Finset.mem_image.2 ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩) hb
      · rfl),
    Finset.prod_image fun i _ j _ h => D.block_injective h]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold ringPart
  split_ifs with h
  · rw [D.block_injective h.choose_spec]
  · exact absurd ⟨i, rfl⟩ h

omit [DecidableEq Sym] in
/-- In a linking, the wire of a pair is the exponential of the clause of its two ends with their
signs. -/
theorem wire_eq_exp_pair {atom : Sym → Atom} {s : Sym → Sign} {X : Finset Sym}
    (hL : IsLinking atom s X L) {p : Sym × Sym} (hp : p ∈ L) :
    CfgSeries.wire p.1 p.2 =
      CfgSeries.exp (CfgSeries.single (pairConfiguration (s p.1) p.1 (s p.2) p.2) 1) := by
  rw [CfgSeries.wire_eq_exp_neg, hL.sign_fst p hp, hL.sign_snd p hp]
  rfl

/-- The wires of the pairs of the cycle, each the exponential of the clause from `o_i` to
`ι_{i+1}`, with their signs, whichever way the pair runs. -/
theorem prod_ite_wire {atom : Sym → Atom} {s : Sym → Sign} {X : Finset Sym}
    (hL : IsLinking atom s X L) (D : CycleData F L) :
    ∏ p ∈ L, (if p ∈ Finset.univ.image D.pair then CfgSeries.wire p.1 p.2 else 1) =
      ∏ i, CfgSeries.exp (CfgSeries.single (pairConfiguration (s (D.outLeaf i)) (D.outLeaf i)
        (s (D.inLeaf (finRotate _ i))) (D.inLeaf (finRotate _ i))) 1) := by
  classical
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 (fun p hp => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact D.pair_mem i),
    Finset.prod_image fun i _ j _ h => D.pair_injective h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [wire_eq_exp_pair hL (D.pair_mem i)]
  rcases D.pair_joins i with h | h
  · rw [h]
  · rw [h, pairConfiguration_comm]

/-- **`e^π` times the test of the cycle is above a ring**: the series of the linking times the
test of the cycle, before execution, is at least a positive multiple of the ring of the stars of
the cycle and the wires of its pairs. -/
theorem exists_smul_ringSeries_le {atom : Sym → Atom} {s : Sym → Sign} {X : Finset Sym}
    (hL : IsLinking atom s X L) (D : CycleData F L) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • CfgSeries.ringSeries D.inLeaf D.outLeaf
        (fun i => (s (D.inLeaf i)).flip) (fun i => (s (D.outLeaf i)).flip) ≤
      (∏ p ∈ L, CfgSeries.wire p.1 p.2) *
        Additive.toMul (∑ b ∈ D.switching.blocks, cycleBlockTest s D b) := by
  classical
  have hW : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • ∏ p ∈ L,
      (if p ∈ Finset.univ.image D.pair then CfgSeries.wire p.1 p.2 else 1) ≤
        ∏ p ∈ L, CfgSeries.wire p.1 p.2 :=
    CfgSeries.exists_smul_prod_le_prod L fun p _ => ⟨1, one_ne_zero, by
      rw [one_smul]
      split_ifs
      · exact le_rfl
      · rw [CfgSeries.wire_eq_exp_neg]
        exact CfgSeries.one_le_exp _⟩
  have hY : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • ∏ b ∈ D.switching.blocks, ringPart s D b ≤
      Additive.toMul (∑ b ∈ D.switching.blocks, cycleBlockTest s D b) := by
    rw [toMul_sum]
    exact CfgSeries.exists_smul_prod_le_prod _ fun b _ => exists_smul_ringPart_le s D b
  obtain ⟨c, hc, hle⟩ := CfgSeries.exists_smul_mul_le_mul hW hY
  rw [prod_ite_wire hL D, prod_ringPart] at hle
  have hring : CfgSeries.ringSeries D.inLeaf D.outLeaf (fun i => (s (D.inLeaf i)).flip)
      (fun i => (s (D.outLeaf i)).flip) =
      (∏ i, CfgSeries.exp (CfgSeries.single (pairConfiguration (s (D.outLeaf i)) (D.outLeaf i)
        (s (D.inLeaf (finRotate _ i))) (D.inLeaf (finRotate _ i))) 1)) *
      ∏ i, CfgSeries.exp (CfgSeries.single (pairConfiguration (s (D.inLeaf i)).flip (D.inLeaf i)
        (s (D.outLeaf i)).flip (D.outLeaf i)) 1) := by
    rw [CfgSeries.ringSeries, mul_comm]
    simp only [Sign.flip_flip]
  exact ⟨c, hc, hring ▸ hle⟩

end CycleTest

/-! ## Step (S5) -/

variable {s : Sym → Sign} {o : Sym} {atom : Sym → Atom}

/-- **At a focus that accepts `[ ]` and no outcome of weight `∞` at `[ ]`, the linking of a
uniform point is acyclic at every switching.** -/
theorem linksAcyclic_of_uniform (hq : q 1) (hq' : ∀ Z : CfgSeries Sym, q Z → Z 1 ≠ ⊤)
    {G : Formula Sym} {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ))
    {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {L : Finset (Sym × Sym)} (hL : IsLinking atom s (Sequent.leaves (G :: Γ)) L)
    (hfL : f = ∏ p ∈ L, CfgSeries.wire p.1 p.2) (w : Switching (Sequent.par G Γ)) :
    w.LinksAcyclic L := by
  by_contra hw
  have hF : (Sequent.par G Γ).DistinctLeaves := (Sequent.distinctLeaves_par G Γ).2 hd
  have hL' : IsLinking atom s (Sequent.par G Γ).leaves L := by rwa [Sequent.leaves_par]
  obtain ⟨D, rfl⟩ := CycleData.exists_of_not_linksAcyclic hF hL' hw
  have hp : Additive.ofMul f ∈ (freeInterpretation q hq s o atom).points (Sequent.par G Γ) := by
    rw [← (freeInterpretation q hq s o atom).seqPoints_eq_points_par hd]
    exact mem_seqPoints_freeInterpretation hq hf
  have hmeet := (starTests hq s o atom (Sequent.par G Γ).leaves).meet_sum D.switching hF
    (sum_cycleBlockTest_mem hq s o atom hF D) hp
  refine hq' _ hmeet ?_
  have hA : Set.range D.inLeaf ∪ Set.range D.outLeaf ⊆ ↑(Sequent.par G Γ).leaves := by
    rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Finset.mem_coe.2
        ((D.switching.wellFormed hF).subset _ (D.block_mem i) (D.inLeaf_mem i))
    · exact Finset.mem_coe.2
        ((D.switching.wellFormed hF).subset _ (D.block_mem i) (D.outLeaf_mem i))
  subst hfL
  exact CfgSeries.expect_apply_one_eq_top D.length_pos _ _ (D.injective_sum_elim hF) hA
    (exists_smul_ringSeries_le hL' D)

/-- **Step (S5) of the converse of Theorem 8.29(3)**: at a focus that accepts `[ ]` and no
outcome of weight `∞` at `[ ]`, a uniform point of `G, Γ` with distinct leaves is `e^π` for a mix
net `π` of the par of the sequent. -/
theorem exists_isMixNet_of_uniform (hq : q 1) (hq' : ∀ Z : CfgSeries Sym, q Z → Z 1 ≠ ⊤)
    {G : Formula Sym} {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ))
    {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ)) :
    ∃ L : Finset (Sym × Sym), IsMixNet atom s (Sequent.par G Γ) L ∧
      f = ∏ p ∈ L, CfgSeries.wire p.1 p.2 := by
  obtain ⟨L, hL, hfL⟩ := exists_eq_prod_wire_of_uniform hq hd hf
  exact ⟨L, ⟨(Sequent.distinctLeaves_par G Γ).2 hd, by rwa [Sequent.leaves_par],
    linksAcyclic_of_uniform hq hq' hd hf hL hfL⟩, hfL⟩

omit [DecidableEq Sym] in
/-- **The paper's focus `=[ ]` meets the hypotheses of step (S5)**: it accepts `[ ]`, and it
accepts no outcome of weight `∞` at `[ ]`, as the only outcome it accepts is `[ ]`, of weight `1`
there. -/
theorem eq_one_meets_focus_hypotheses :
    (fun Z : CfgSeries Sym => Z = 1) 1 ∧ ∀ Z : CfgSeries Sym, Z = 1 → Z 1 ≠ ⊤ :=
  ⟨rfl, fun Z hZ => by rw [hZ, CfgSeries.one_apply_one]; exact ENNReal.one_ne_top⟩

/-- **Step (S5) at `=[ ]`**: a uniform point of `G, Γ` with distinct leaves, at the focus `=[ ]`,
is `e^π` for a mix net `π` of the par of the sequent. -/
theorem exists_isMixNet_of_uniform_eq_one {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations (fun Z => Z = 1) s o atom) (G :: Γ)) :
    ∃ L : Finset (Sym × Sym), IsMixNet atom s (Sequent.par G Γ) L ∧
      f = ∏ p ∈ L, CfgSeries.wire p.1 p.2 :=
  exists_isMixNet_of_uniform (q := fun Z => Z = 1) eq_one_meets_focus_hypotheses.1
    eq_one_meets_focus_hypotheses.2 hd hf

end CfgMixNets

end Contraction.AtOne
