import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.SlackInterpretations
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.LiteralTests
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Recorders
import TranscendentalSyntaxMathlib.ProofNets.LeafTensors
import TranscendentalSyntaxMathlib.UniformPoints.SlackBlockTests

/-!
# The free type of atoms over `Kar(Cfg)`, and step (S1) of the converse of Theorem 8.29(3)

Paper III (Logic) at main 67ceca11, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`,
`app-proofs-configurations.tex`, in one set of symbols, in the model of `ProductModel.lean`:
"Let `c_0 ≠ c_1` be constants, `P := e^{[a^+(y)]}` and `T := e^{-1} e^{[a^-(y)]}`. A test
`e^{[a^-(t')]}` meets `e^{[a^+(t)]}`, when `t` and `t'` unify, through `n!` bijections at size
`n`, so in `∑_n n!/(n!)^2 [ ] = e [ ]`" and "`P_f := ({P}, {T})`"; then step (S1): "Read every
atom as `P_f`, fix a switching and a block `b`, and test the leaves outside `b` by `T` and `P`.
[...] the composite is a constant times `∑_K f(K) K|_b`, where `K|_b` keeps the literals of `K`
at the leaves of `b` and its plain terms. By (B2) it is a constant times
`∏_{l ∈ b} e^{[a_l^±(y)]}`. So no `K` has a plain term, the literals of `K` at the leaves of one
block have bare and pairwise distinct variables, and each leaf has literals in some `K`."

* **The free type** (`freeWeight`, `freeSeries`, `freeType`, `side_freeType`): the point
  `e^{[o⁺(y)]}` and the test `e⁻¹ e^{[o⁻(y)]}` on `o`, where `e` is `expScalar 1`. They meet in
  `[ ]` (`expect_freeSeries_mul_freeSeries_flip`), so `P_f` is a type at every focus that accepts
  `[ ]`, `=[ ]` among them. The free series is the series of the argument `y` among the series
  `w_t e^{[o^t(u)]}` of the arguments `u` (`typeSeries`, `typeSeries_var`), each of which meets
  the free series of the other sign in `[ ]` (`expect_typeSeries_mul_freeSeries_flip`, by
  `CfgSeries.expect_exp_literalOf_mul_exp_literal`); `Cfg/Logic/GroundLiteralTypes.lean` reads
  atoms by them.
* **The interpretation by free types** (`freeInterpretation`, `freeInterpretation_mem`,
  `mem_seqPoints_freeInterpretation`, `leafPoints_freeInterpretation`, `mem_leaf_freeType`,
  `leafTests_freeInterpretation`): every atom read as `P_f`. It is one of the interpretations of
  Definition 8.17 (`CfgSeries.slackInterpretations`), so every uniform point is a point in it. The
  point of a leaf `l` is the free series at `l` of its sign, and its test the dual, as renaming
  `o ↦ l` changes the symbols of literals only, not their arguments (`relabel_swap_typeSeries`,
  `relabel_swap_freeSeries`).
* **Step (S1)** (`smul_pushforward_deleteOn_eq_prod`): for a point `f` of a sequent `G, Γ` with
  distinct leaves, a switching of the par of the sequent and a block `b` of it, testing the leaves
  outside `b` by their tests deletes the literals of `f` on them (`Configuration.deleteOn`), up to
  the product of the weights of the tests (`CfgSeries.expect_mul_prod_exp_literal`); by (B2) of
  Lemma BT (`UniformPoints/SlackBlockTests.lean`) the result is the product of the points of the
  leaves of `b`. So every configuration `K` of nonzero weight in `f`, without its literals outside
  `b`, is a product of powers of the lone literals `[l^{s l}(y)]` at the leaves `l` of `b`, which
  have bare and pairwise distinct variables (`exists_deleteOn_eq_prod_pow`); `K` has no plain term
  (`deleteOn_univ_eq_one`); and each leaf has a literal in some `K` (`exists_mem_heads`).

The paper reads `f` as uniform; the statements here take a point in the interpretation by free
types, which every uniform point is (`mem_seqPoints_freeInterpretation`). The focus is any that
accepts `[ ]`, `=[ ]` among them. The declarations are in the namespace `CfgMixNets` of the
converse of Theorem 8.29(3).

Package declarations used: `CfgSeries.AtomType`, `CfgSeries.AtomType.side`,
`CfgSeries.AtomType.leaf`, `CfgSeries.slackInterpretation`, `CfgSeries.slackInterpretations`
(from `SlackInterpretations.lean`); `CfgSeries.HasLiteral`, `CfgSeries.execute_eq` (from
`ProductModel.lean`);
`UniformPoints.SlackInterpretation.execute_sum_add_mem_sum_leafPoints_of_mem_seqPoints` (from
`UniformPoints/SlackBlockTests.lean`); `UniformPoints.SlackInterpretation.seqPoints`,
`UniformPoints.slackUniformPoints` (from `UniformPoints/Slack.lean`);
`CfgLiterals.literalOf`, `CfgLiterals.literalConfiguration`,
`CfgLiterals.mem_heads_literalConfiguration`,
`Configuration.deleteOn`, `Configuration.deleteOn_deleteOn`, `Configuration.deleteOn_prod`,
`Configuration.deleteOn_pow`,
`Configuration.deleteOn_literalConfiguration_of_mem`, `Configuration.mem_heads_deleteOn`,
`CfgSeries.expect_exp_literalOf_mul_exp_literal`, `CfgSeries.expect_mul_prod_exp_literal`,
`CfgSeries.supportedOn_exp_literalOf`, `CfgSeries.supportedOn_prod_exp_literal`,
`CfgSeries.le_prod_apply_prod` (from `Lists/AtOne/Cfg/LiteralTests.lean`);
`CfgSeries.pushforward_apply_ne_zero` (from `Lists/AtOne/Cfg/Recorders.lean`);
`CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`); `Configuration.relabel_mk`,
`Configuration.relabel_mul` (from `Lists/AtOne/Relabelling.lean`); `Configuration.heads_mul` (from
`Lists/AtOne/Series.lean`); `CfgSeries.expScalar`, `CfgSeries.expScalar_ne_top`,
`CfgSeries.one_le_expScalar` (from `Lists/AtOne/Cfg/Injectivity.lean`); `CfgSeries.exp`,
`CfgSeries.le_exp`, `CfgSeries.single`, `CfgSeries.single_apply_self`, `CfgSeries.smul_apply`,
`CfgSeries.smul_mul'`, `CfgSeries.mul_smul'`, `CfgSeries.pushforward`,
`CfgSeries.pushforward_apply`, `CfgSeries.pushforward_smul`, `CfgSeries.pushforward_exp`,
`CfgSeries.pushforward_single` (from `Lists/AtOne/Cfg/Product.lean`); `CfgSeries.expect_smul`
(from `Lists/AtOne/Cfg/Expectation.lean`); `Switching.leftmost`, `Switching.biUnion_blocks` (from
`ProofNets/Switchings.lean`); `Sequent.leaves_par` (from `ProofNets/ParInversion.lean`);
`Formula.leaves_nonempty` (from `ProofNets/LeafTensors.lean`). Core declarations used: `Sign`,
`Sign.flip`, `GroundSemantics.relabelClause`, `GroundSemantics.relabelItem`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open UniformPoints (SlackInterpretation slackUniformPoints)
open scoped ENNReal Pointwise

universe u w

namespace CfgMixNets

variable {Sym : Type u}

/-! ## The free type -/

/-- **The weight of the free series** of the sign `t`: `1` for `+` and `e⁻¹` for `-`, where `e`
is `expScalar 1`. -/
noncomputable def freeWeight : Sign → ℝ≥0∞
  | .pos => 1
  | .neg => (CfgSeries.expScalar 1)⁻¹

/-- The number `e`, `expScalar 1`, is not `0`. -/
theorem expScalar_one_ne_zero : CfgSeries.expScalar (1 : ℝ≥0∞) ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (CfgSeries.one_le_expScalar 1)).ne'

/-- The weights of the free series are not `0`. -/
theorem freeWeight_ne_zero (t : Sign) : freeWeight t ≠ 0 := by
  cases t
  · exact one_ne_zero
  · exact ENNReal.inv_ne_zero.2 (CfgSeries.expScalar_ne_top ENNReal.one_ne_top)

/-- The weights of the free series of the two signs multiply to `e⁻¹`. -/
theorem freeWeight_mul_freeWeight_flip (t : Sign) :
    freeWeight t * freeWeight t.flip = (CfgSeries.expScalar 1)⁻¹ := by
  cases t
  · exact one_mul _
  · exact mul_one _

/-- **The series of an argument** at `a` of the sign `t`: `e^{[a⁺(u)]}` for `+` and
`e⁻¹ e^{[a⁻(u)]}` for `-`, with the weights of the free series. -/
noncomputable def typeSeries (a : Sym) (t : Sign) (u : Term Sym) : CfgSeries Sym :=
  freeWeight t • CfgSeries.exp (CfgSeries.single (CfgLiterals.literalOf t a u) 1)

/-- **The free series** at `a` of the sign `t`: `e^{[a⁺(y)]}` for `+`, the point `P` of `P_f`
renamed to `a`, and `e⁻¹ e^{[a⁻(y)]}` for `-`, its test `T`. -/
noncomputable def freeSeries (a : Sym) (t : Sign) : CfgSeries Sym :=
  freeWeight t • CfgSeries.exp (CfgSeries.single (CfgLiterals.literalConfiguration t a) 1)

/-- The free series is the series of the argument `y`. -/
theorem typeSeries_var (a : Sym) (t : Sign) : typeSeries a t (.var 0) = freeSeries a t :=
  rfl

/-- A finite product of free series is the product of their weights times the product of the
exponentials of their lone literals. -/
theorem prod_freeSeries (B : Finset Sym) (t : Sym → Sign) :
    ∏ l ∈ B, freeSeries l (t l) = (∏ l ∈ B, freeWeight (t l)) •
      ∏ l ∈ B, CfgSeries.exp (CfgSeries.single (CfgLiterals.literalConfiguration (t l) l) 1) :=
  Finset.prod_smul _ _ _

/-- The literals of the series of an argument at `a` of the sign `t` are `a^t`. -/
theorem hasLiteral_typeSeries {a : Sym} {t : Sign} {u : Term Sym} {b : Sym} {s' : Sign}
    (h : CfgSeries.HasLiteral (typeSeries a t u) b s') : b = a ∧ s' = t := by
  obtain ⟨E, hE, hp⟩ := h
  have hE' : CfgSeries.exp (CfgSeries.single (CfgLiterals.literalOf t a u) 1) E ≠ 0 :=
    fun h0 => hE (by rw [typeSeries, CfgSeries.smul_apply, h0, mul_zero])
  obtain ⟨rfl, rfl⟩ :=
    Prod.mk.inj (Set.mem_singleton_iff.1 (CfgSeries.supportedOn_exp_literalOf t a u E hE' hp))
  exact ⟨rfl, rfl⟩

/-- The literals of the free series at `a` of the sign `t` are `a^t`. -/
theorem hasLiteral_freeSeries {a : Sym} {t : Sign} {b : Sym} {s' : Sign}
    (h : CfgSeries.HasLiteral (freeSeries a t) b s') : b = a ∧ s' = t :=
  hasLiteral_typeSeries (u := .var 0) h

/-- **The series of an argument meets the free series of the other sign in `[ ]`**:
`E_a[w_t e^{[a^t(u)]} · w_{-t} e^{[a^{-t}(y)]}]` is `[ ]`, for either sign `t` and every argument
`u`, as the meet of the exponentials is `e [ ]` and the weights multiply to `e⁻¹`. -/
theorem expect_typeSeries_mul_freeSeries_flip (a : Sym) (t : Sign) (u : Term Sym) :
    CfgSeries.expect {a} (typeSeries a t u * freeSeries a t.flip) = 1 := by
  rw [typeSeries, freeSeries, CfgSeries.smul_mul', CfgSeries.mul_smul', CfgSeries.expect_smul,
    CfgSeries.expect_smul, CfgSeries.expect_exp_literalOf_mul_exp_literal, smul_smul, smul_smul,
    freeWeight_mul_freeWeight_flip,
    ENNReal.inv_mul_cancel expScalar_one_ne_zero (CfgSeries.expScalar_ne_top ENNReal.one_ne_top),
    one_smul]

/-- **The free point meets the free test in `[ ]`**: `E_a[e^{[a^t(y)]} · e⁻¹ e^{[a^{-t}(y)]}]`
is `[ ]`, for either sign `t`. -/
theorem expect_freeSeries_mul_freeSeries_flip (a : Sym) (t : Sign) :
    CfgSeries.expect {a} (freeSeries a t * freeSeries a t.flip) = 1 :=
  expect_typeSeries_mul_freeSeries_flip a t (.var 0)

/-- **The free type `P_f`** on `o`, at a focus `q` that accepts `[ ]`: the point `e^{[o⁺(y)]}`
and the test `e⁻¹ e^{[o⁻(y)]}`. -/
noncomputable def freeType (q : CfgSeries Sym → Prop) (hq : q 1) (o : Sym) :
    CfgSeries.AtomType q o where
  points := {freeSeries o .pos}
  tests := {freeSeries o .neg}
  hasLiteral_points u hu _ _ h := by
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact hasLiteral_freeSeries h
  hasLiteral_tests x hx _ _ h := by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hasLiteral_freeSeries h
  meet u hu x hx := by
    rw [Set.mem_singleton_iff] at hu hx
    subst hu hx
    rw [show freeSeries o .neg = freeSeries o Sign.pos.flip from rfl,
      expect_freeSeries_mul_freeSeries_flip]
    exact hq

/-- The side of the sign `t` of the free type is the free series of `t`: the point for `+`, the
test for `-`. -/
theorem side_freeType (q : CfgSeries Sym → Prop) (hq : q 1) (o : Sym) (t : Sign) :
    (freeType q hq o).side t = {freeSeries o t} := by
  cases t <;> rfl

/-! ## The interpretation by free types -/

variable [DecidableEq Sym]

/-- Renaming `o ↦ l` takes the series of an argument at `o` to that at `l`, with its sign and
argument: the renaming changes the symbols of literals only, not their arguments. -/
theorem relabel_swap_typeSeries (o l : Sym) (t : Sign) (u : Term Sym) :
    CfgSeries.relabel (Equiv.swap o l) (typeSeries o t u) = typeSeries l t u := by
  rw [typeSeries, typeSeries, CfgSeries.relabel, CfgSeries.pushforward_smul,
    CfgSeries.pushforward_exp (Configuration.relabel_mul _) rfl, CfgSeries.pushforward_single,
    CfgLiterals.literalOf, CfgLiterals.literalOf, Configuration.relabel_mk]
  simp [GroundSemantics.relabelClause, GroundSemantics.relabelItem]

/-- Renaming `o ↦ l` takes the free series at `o` to that at `l`, with its sign. -/
theorem relabel_swap_freeSeries (o l : Sym) (t : Sign) :
    CfgSeries.relabel (Equiv.swap o l) (freeSeries o t) = freeSeries l t :=
  relabel_swap_typeSeries o l t (.var 0)

variable {Atom : Type w}

/-- **The interpretation by free types** at a focus `q` that accepts `[ ]`, for the signs `s` and
the atoms `atom` of the leaves: every atom read as `P_f` on `o`. -/
noncomputable def freeInterpretation (q : CfgSeries Sym → Prop) (hq : q 1) (s : Sym → Sign)
    (o : Sym) (atom : Sym → Atom) :
    SlackInterpretation (fun σ : Additive (CfgSeries Sym) => q (Additive.toMul σ)) s :=
  CfgSeries.slackInterpretation q s o atom fun _ => freeType q hq o

variable {q : CfgSeries Sym → Prop} {hq : q 1} {s : Sym → Sign} {o : Sym} {atom : Sym → Atom}

/-- The interpretation by free types is one of the interpretations of Definition 8.17. -/
theorem freeInterpretation_mem :
    freeInterpretation q hq s o atom ∈ CfgSeries.slackInterpretations q s o atom :=
  ⟨fun _ => freeType q hq o, rfl⟩

variable (hq) in
/-- **A uniform point is a point in the interpretation by free types**, at every focus that
accepts `[ ]`, given as `hq`. -/
theorem mem_seqPoints_freeInterpretation {Γ : List (Formula Sym)} {z : Additive (CfgSeries Sym)}
    (hz : z ∈ slackUniformPoints (CfgSeries.slackInterpretations q s o atom) Γ) :
    z ∈ (freeInterpretation q hq s o atom).seqPoints Γ :=
  hz _ freeInterpretation_mem

/-- The point of the leaf `l` in the interpretation by free types: the free series at `l` of its
sign. -/
theorem leafPoints_freeInterpretation (l : Sym) :
    (freeInterpretation q hq s o atom).leafPoints l = {Additive.ofMul (freeSeries l (s l))} := by
  show (freeType q hq o).leaf l (s l) = _
  rw [CfgSeries.AtomType.leaf, side_freeType, Set.image_singleton, relabel_swap_freeSeries]

/-- The test of the leaf `l` in the interpretation by free types: the free series at `l` of the
other sign. -/
theorem leafTests_freeInterpretation (l : Sym) :
    (freeInterpretation q hq s o atom).leafTests l =
      {Additive.ofMul (freeSeries l (s l).flip)} := by
  show (freeType q hq o).leaf l (s l).flip = _
  rw [CfgSeries.AtomType.leaf, side_freeType, Set.image_singleton, relabel_swap_freeSeries]

/-- The series of the free type at the leaf `l` with the sign `t'`: the free series at `l`. -/
theorem mem_leaf_freeType {l : Sym} {t' : Sign} {v : Additive (CfgSeries Sym)} :
    v ∈ (freeType q hq o).leaf l t' ↔ v = Additive.ofMul (freeSeries l t') := by
  rw [CfgSeries.AtomType.leaf, side_freeType, Set.image_singleton, relabel_swap_freeSeries,
    Set.mem_singleton_iff]

/-! ## Step (S1) -/

/-- **Step (S1) of the converse of Theorem 8.29(3)**: for a point `f` of `G, Γ` in the
interpretation by free types and a block `b` of a switching of the par of the sequent, testing
the leaves outside `b` by their free tests deletes the literals of `f` on them, up to the product
of the weights of the tests, and the result is the product of the free points of the leaves of
`b`, by (B2) of Lemma BT. -/
theorem smul_pushforward_deleteOn_eq_prod {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) (w : Switching (Sequent.par G Γ)) {b : Finset Sym}
    (hb : b ∈ w.blocks) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈ (freeInterpretation q hq s o atom).seqPoints (G :: Γ)) :
    (∏ l ∈ Sequent.leaves (G :: Γ) \ b, freeWeight (s l).flip) •
        CfgSeries.pushforward (Configuration.deleteOn ↑(Sequent.leaves (G :: Γ) \ b)) f =
      ∏ l ∈ b, freeSeries l (s l) := by
  have hτ : ∀ l, Additive.ofMul (freeSeries l (s l).flip) ∈
      (freeInterpretation q hq s o atom).leafTests l := fun l => by
    rw [leafTests_freeInterpretation]
    exact Set.mem_singleton _
  have h0 : ∀ l, ∀ v ∈ (freeInterpretation q hq s o atom).leafPoints l,
      UniformPoints.OneSetExecution.execute {l} (v + Additive.ofMul (freeSeries l (s l).flip)) =
        0 := by
    intro l v hv
    rw [leafPoints_freeInterpretation, Set.mem_singleton_iff] at hv
    subst hv
    exact congrArg Additive.ofMul (expect_freeSeries_mul_freeSeries_flip l (s l))
  have hsum : ∑ l ∈ b, (freeInterpretation q hq s o atom).leafPoints l =
      {∑ l ∈ b, Additive.ofMul (freeSeries l (s l))} := by
    rw [← Set.finsetSum_singleton]
    exact Finset.sum_congr rfl fun l _ => leafPoints_freeInterpretation l
  have h := UniformPoints.SlackInterpretation.execute_sum_add_mem_sum_leafPoints_of_mem_seqPoints
    (fun l _ => hτ l) (fun l _ => h0 l) hd w hb hf
  rw [hsum, Set.mem_singleton_iff] at h
  have h' := congrArg Additive.toMul h
  simp only [CfgSeries.execute_eq, toMul_ofMul, toMul_add, toMul_sum] at h'
  have hprod : ∏ l ∈ Sequent.leaves (G :: Γ) \ b, freeSeries l (s l).flip =
      (∏ l ∈ Sequent.leaves (G :: Γ) \ b, freeWeight (s l).flip) •
        ∏ l ∈ Sequent.leaves (G :: Γ) \ b,
          CfgSeries.exp (CfgSeries.single (CfgLiterals.literalConfiguration (s l).flip l) 1) :=
    Finset.prod_smul _ _ _
  rw [hprod, CfgSeries.smul_mul', CfgSeries.expect_smul, mul_comm _ f, ← Finset.coe_sdiff,
    CfgSeries.expect_mul_prod_exp_literal s _ f fun K hK a _ s' hs' =>
      (hf.1 a s' ⟨K, hK, hs'⟩).2] at h'
  exact h'

/-- **(S1): the literals at the leaves of a block are lone, with distinct variables**: a
configuration of nonzero weight in a point of `G, Γ` in the interpretation by free types, without
its literals outside a block `b`, is a product of powers of the lone literals `[l^{s l}(y)]` at
the leaves of `b`. -/
theorem exists_deleteOn_eq_prod_pow {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) (w : Switching (Sequent.par G Γ)) {b : Finset Sym}
    (hb : b ∈ w.blocks) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈ (freeInterpretation q hq s o atom).seqPoints (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) :
    ∃ n : Sym → ℕ, K.deleteOn ↑(Sequent.leaves (G :: Γ) \ b) =
      ∏ l ∈ b, CfgLiterals.literalConfiguration (s l) l ^ n l := by
  have hne : (∏ l ∈ b, freeSeries l (s l)) (K.deleteOn ↑(Sequent.leaves (G :: Γ) \ b)) ≠ 0 := by
    rw [← smul_pushforward_deleteOn_eq_prod hd w hb hf, CfgSeries.smul_apply]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => freeWeight_ne_zero _)
      (CfgSeries.pushforward_apply_ne_zero _ hK)
  rw [prod_freeSeries b s, CfgSeries.smul_apply] at hne
  exact CfgSeries.supportedOn_prod_exp_literal s b _ (right_ne_zero_of_mul hne)

/-- Every leaf of a formula lies in a block of its leftmost switching. -/
theorem exists_mem_blocks_leftmost {F : Formula Sym} {l : Sym} (hl : l ∈ F.leaves) :
    ∃ b ∈ (Switching.leftmost F).blocks, l ∈ b := by
  rw [← (Switching.leftmost F).biUnion_blocks, Finset.mem_biUnion] at hl
  exact hl

/-- **(S1): no plain term**: a configuration of nonzero weight in a point of `G, Γ` in the
interpretation by free types has no item but literals. -/
theorem deleteOn_univ_eq_one {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈ (freeInterpretation q hq s o atom).seqPoints (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) : K.deleteOn Set.univ = 1 := by
  obtain ⟨l, hl⟩ := (Sequent.par G Γ).leaves_nonempty
  obtain ⟨b, hb, -⟩ := exists_mem_blocks_leftmost hl
  obtain ⟨n, hn⟩ := exists_deleteOn_eq_prod_pow hd _ hb hf hK
  have h := congrArg (Configuration.deleteOn Set.univ) hn
  rw [Configuration.deleteOn_deleteOn, Set.union_univ, Configuration.deleteOn_prod] at h
  rw [h]
  exact Finset.prod_eq_one fun l _ => by
    rw [Configuration.deleteOn_pow,
      Configuration.deleteOn_literalConfiguration_of_mem (Set.mem_univ l), one_pow]

/-- **(S1): each leaf has literals**: for a point of `G, Γ` in the interpretation by free types,
each leaf `l` has a literal, of the sign `s l`, in some configuration of nonzero weight. -/
theorem exists_mem_heads {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈ (freeInterpretation q hq s o atom).seqPoints (G :: Γ))
    {l : Sym} (hl : l ∈ Sequent.leaves (G :: Γ)) : ∃ K, f K ≠ 0 ∧ (s l, l) ∈ K.heads := by
  rw [← Sequent.leaves_par] at hl
  obtain ⟨b, hb, hlb⟩ := exists_mem_blocks_leftmost hl
  have hP : (∏ l' ∈ b, CfgSeries.exp (CfgSeries.single
      (CfgLiterals.literalConfiguration (s l') l') 1))
        (∏ l' ∈ b, CfgLiterals.literalConfiguration (s l') l') ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (CfgSeries.le_prod_apply_prod b _ _)).ne'
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l' _ => ?_)
    refine (lt_of_lt_of_le ?_ (CfgSeries.le_exp _ _)).ne'
    rw [CfgSeries.single_apply_self]
    exact one_pos
  have hE : CfgSeries.pushforward (Configuration.deleteOn ↑(Sequent.leaves (G :: Γ) \ b)) f
      (∏ l' ∈ b, CfgLiterals.literalConfiguration (s l') l') ≠ 0 := by
    have h := congrArg (fun σ : CfgSeries Sym =>
      σ (∏ l' ∈ b, CfgLiterals.literalConfiguration (s l') l'))
      (smul_pushforward_deleteOn_eq_prod hd _ hb hf)
    simp only [CfgSeries.smul_apply, prod_freeSeries b s] at h
    have hne := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l' (_ : l' ∈ b) =>
      freeWeight_ne_zero (s l')) hP
    rw [← h] at hne
    exact right_ne_zero_of_mul hne
  rw [CfgSeries.pushforward_apply] at hE
  obtain ⟨⟨K, hKE⟩, hK⟩ := not_forall.1 fun h => hE (tsum_eq_zero_iff.2 h)
  have hmem : (s l, l) ∈ (K.deleteOn ↑(Sequent.leaves (G :: Γ) \ b)).heads := by
    rw [hKE, ← Finset.mul_prod_erase b _ hlb, Configuration.heads_mul]
    exact Or.inl (CfgLiterals.mem_heads_literalConfiguration.2 rfl)
  exact ⟨K, hK, (Configuration.mem_heads_deleteOn.1 hmem).1⟩

end CfgMixNets

end Contraction.AtOne
