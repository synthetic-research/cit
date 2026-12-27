import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.LadderFloors
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.Rescaling

/-!
# Theorem 8.29(2)

Paper III (Logic) at main 53df42cb, Theorem 8.29 (LOG-468), item (2): "At a focus that accepts an
invertible scalar `λ[ ]`, `0 < λ < ∞`, and some other scalar, the uniform points of every sequent
are exactly the series of its proof nets", and its proof, `app-proofs-configurations.tex`: "A type
slack at a focus is slack at every larger one, and maps do not depend on the focus, so the uniform
points at a focus `φ` are among those at each `=s` with `φ(s)`. Let `φ` accept `λ[ ]` and another
scalar `s`; by (3) a uniform `f` is `λ^{1 - χ} e^π` for a mix net `π`. [...] the weight at a
`T ≥ j` gives `λ^{1 - χ} s^{χ - 1} = [ ]`, so `χ = 1`." Read for the interpretations of
Definition 8.17 with every atom on one symbol (`CfgSeries.slackInterpretations`), in the model of
`ProductModel.lean`, which is the paper's `Cfg` (below), for every type `Sym` of symbols. The
paper's scalar `s` is any series `σ` without literals that the focus accepts, other than `λ[ ]`.

* **Smaller foci** (`CfgSeries.AtomType.mono`, `CfgSeries.AtomType.leaf_mono`,
  `CfgSeries.slackUniformPoints_anti`): a type of an atom at a focus is one at every focus that
  accepts the outcomes the first accepts, with the same points and tests; and, over every model
  of the rules, the types of the formulas and the points of a nonempty sequent do not depend on
  the focus (`UniformPoints.SlackInterpretation.seqPoints_cons_congr`, in
  `UniformPoints/Slack.lean`); so a uniform point of a nonempty sequent at a focus is one at every
  focus whose outcomes the first accepts, at `=λ[ ]` when the first accepts `λ[ ]`.
* **The weight at `[ ]`** (`CfgMixNets.smul_prod_wire_apply_one`): for a linking `π`, `c e^π`
  has the weight `c` at `[ ]`, as `e^π` has the weight `1` there.
* **Two invertible scalars** (`CfgMixNets.exists_isProofNet_of_uniform_smul_ne`,
  `CfgMixNets.mem_slackUniformPoints_iff_isProofNet_of_smul_ne`): the paper's case `s = μ[ ]`,
  `0 < μ < ∞`, `μ ≠ λ`, both inclusions. By the converse of (3) at `=λ[ ]` and at `=μ[ ]`, a
  uniform point of `G, Γ` with distinct leaves is `(λ⁻¹)^{|π| - t - 1} e^π` and
  `(μ⁻¹)^{|π'| - t - 1} e^{π'}` for mix nets `π` and `π'` of the par of the sequent, `t` its
  number of tensors; `|π| = |π'|`, as a linking has one pair per positive leaf, so the weights at
  `[ ]` give `|π| = t + 1`, `χ = 1`, and a mix net with `χ = 1` is a proof net
  (`IsMixNet.isProofNet_of_card_eq`).
* **Invertible series** (`Configuration.eq_one_of_mul_eq_one`,
  `CfgSeries.eq_smul_one_of_mul_eq_one`): "if `a · b = [ ]` for scalars `a` and `b`, then `a`
  and `b` are positive finite multiples of `[ ]`", for all series `a` and `b`: only `[ ]` divides
  `[ ]`, so `a([ ]) b([ ]) = 1`, and `a(K) b([ ]) ≤ (a · b)(K) = 0` at every `K ≠ [ ]`.
* **The ladder case** (`CfgMixNets.pow_mul_pow_eq_one_of_mem_seqPoints`): "the composite is
  `s^{χ - 1} p_{P_o}`, and `λ^{1 - χ} s^{χ - 1} p_{P_o}` must be a point `p_j`: the codes give
  `j = P_o`, and the weight at a `T ≥ j` gives `λ^{1 - χ} s^{χ - 1} = [ ]`". For a series `c`
  without literals and a mix net `π` of the par of `G, Γ` with `|π| = t + n + 1`: if `c^n e^π`
  is a point of the sequent when every atom is typed by the ladder of `σ`
  (`CfgMixNets.ladderInterpretation`, in `Ladders.lean`), then `c^n σ^n = [ ]`. At the root
  block `b` of the leftmost switching, with the block tests with the floor `0` at the other
  blocks (`CfgMixNets.ladderBlockTests`, in `LadderFloors.lean`), (B2) makes the composite a
  product `∏_{l ∈ b} p_{j_l}` of leaf points (`CfgMixNets.exists_eq_prod_ladderPoint`); the
  composite law, for a proof of `π` with its `n` counted mix rules, makes it `c^n σ^n` times
  another such product `∏_{l ∈ b} p_{k_l}`
  (`UniformPoints.SlackInterpretation.BlockTests.exists_execute_add_linkSeries_of_switching`);
  and the extraction gives `c^n σ^n = [ ]` (`CfgMixNets.eq_one_of_mul_prod_ladderPoint_eq`).
* **The converse of Theorem 8.29(2)** (`CfgMixNets.exists_isProofNet_of_uniform`): one
  inclusion, at every focus that accepts `λ[ ]`, `0 < λ < ∞`, and a series `σ ≠ λ[ ]` without
  literals: a uniform point of `G, Γ` with distinct leaves is `e^π` for a proof net `π` of the
  par of the sequent. By the converse of (3) at `=λ[ ]`, it is `(λ⁻¹)^n e^π` for a mix net `π`,
  `n = |π| - t - 1 = χ - 1`; the ladder case gives `(λ⁻¹[ ])^n σ^n = [ ]`; if `n ≥ 1`, then `σ`
  is invertible, so `σ = μ[ ]` with `0 < μ < ∞`, and `(λ⁻¹ μ)^n = 1` gives `μ = λ`, which is
  excluded. So `χ = 1`, and `π` is a proof net.
* **Theorem 8.29(2)** (`CfgMixNets.mem_slackUniformPoints_iff_isProofNet`): both inclusions, at
  every such focus, for nonempty sequents with distinct leaves; the inclusion from nets, at
  every focus, is `CfgSeries.prod_wire_mem_slackUniformPoints`.

The model of `ProductModel.lean` is Paper III's `Cfg` itself, not another model of the rules.
Its series are the paper's, configurations with weights in `[0, ∞]` (`CfgSeries`, in
`Lists/AtOne/Cfg/Product.lean`); its sum is the product of series, and its execution on `R` is
the expectation `E_R` (`CfgSeries.execute_eq`). Read in `Sym`, for interfaces with pairwise no
common symbol, as the paper replaces all but one of the interfaces that share symbols by
relabelled copies (Definition 2.7), the paper's `Cfg` (`InterfaceCfg`, in
`Lists/AtOne/Cfg/Interfaces.lean`) has as morphisms `R → S` the series that lie on `R* ⊗ S`
(`InterfaceCfg.homEquiv`); its composite `Z' ∘ Z = E_S[Z · Z']` (`InterfaceCfg.toSym_comp`) is
the execution of the model on `S` (`InterfaceCfg.toSym_comp_execute`); its identity is
`id_R = e^{w_R}` (`InterfaceCfg.toSym_id`); its tensor is the product, `Z ⊗ Z' = Z · Z'`
(`InterfaceCfg.toSym_tensorHom_of_disjoint`); and its scalars are the series without literals
(`InterfaceCfg.scalarEquiv`), the scalars of the model (`CfgSeries.isScalar_iff`). The Lean holds
for every type `Sym` of symbols, so for the paper's infinite `Sym`. The types of formulas with
distinct leaves in this model, read in `Sym`, are the slack types of Definition 8.13 over `Cfg`,
with the par defined directly in place of `(A* ⊗ B*)*` (`CalculusCfg.mem_formulaType_iff`, in
`SlackTypes.lean`).

The readings are the paper's own scope, so none narrows the statement. One set of symbols:
Section 2.1 recalls that "Paper I fixes a set `Sym` of symbols" (`s2-interfaces.tex` 74-76 at
53df42cb), and Definition 2.7 assumes it infinite (390-391). Every atom on one symbol: "An
interpretation assigns to each atom a type of this kind on the interface `{a}` with the sign
`+`" (Definition 5.1, `s5-proofs.tex` 113-121), over `Kar(Cfg)` "each atom on `({a}, e^{w_a})`"
(Definition 8.17, `s8-configurations.tex` 974-982), whose idempotent is the identity
`id_{a} = e^{w_a}` of `Cfg` (Definition 8.1, 112-119), so the points and tests of the type of
an atom are the series on `{a}` with the sign `+` and with the sign `-` (`CfgSeries.AtomType`),
relabelled `a ↦ l` at a leaf `l`. Nonempty sequents with distinct leaves, through the par of
the sequent: "a sequent, a nonempty list of formulas taken up to order, is the par of its
formulas" (`s5-proofs.tex` 42-43), and "its interface has a symbol `a_i` for each leaf `i`"
(54-55); the points of a sequent with distinct leaves are those of its par
(`UniformPoints.SlackInterpretation.seqPoints_eq_points_par`). The paper's scalars are the series
without literals, and a focus is "a predicate `φ` on the scalars" (`s3-observation.tex` 79),
read as a predicate `q` on series that is applied to scalars only, the outcomes `E_a[u · x]` of
the types of the atoms.

Differences from the paper's proof. At two invertible scalars: (a1) the paper reads `π' = π` off
the support; here the weights at `[ ]` are compared, with `|π| = |π'|` from one pair per positive
leaf; (a2) the paper leaves "`χ = 1`, so `π` is a proof net" implicit; here it goes through the
count of the preamble of its proof, "a proof of a mix net uses `χ - 1` binary mixes", for a proof
of the mix net, which exists by Fleury and Retoré's theorem, as in the inclusion from mix nets of
(3). In the ladder case: (b1) one ladder argument covers every `σ ≠ λ[ ]`, invertible or not,
where the paper uses it for the `s` that are not invertible; (b2) (B2) is applied at any block of
any switching, here the root block of the leftmost switching, not at an atom component, so the
paper's case without an atom component, its cut with `e^ρ` and Theorem 8.3(3) are not used;
(b3) the composite `s^{χ - 1} ∏_{l ∈ b} p_{k_l}` is computed by induction on a proof of the mix
net with its `χ - 1` mix rules counted (Fleury and Retoré), through the snake property and the
split law of the floors, not by the walk over the forest; (b4) `λ^{1 - χ} s^{χ - 1} = [ ]` is
read off by testing with ground literals of the codes at a `T` with `T ≥ k_l` and `T ≥ j_l` for
every `l ∈ b`, and then `χ ≥ 2` would make `s` invertible, so `s = μ[ ]` with `μ = λ`, which is
excluded, with the lemma on `a · b = [ ]` for all series; (b5) the codes are numerals on the
symbol `o`, the weight `s^{1 - #{l ∈ b : P_l > T_l}}` is written "`s` if no leaf has `P > T`,
else `[ ]`", and `τ_S` is a family of block tests of Lemma BT, with the split law from the
one-leaf split; (b6) the readings above. The declarations of the converse are in the namespace
`CfgMixNets` of the converse of Theorem 8.29(3).

Package declarations used: `UniformPoints.SlackInterpretation.leafPoints`,
`UniformPoints.SlackInterpretation.seqPoints`,
`UniformPoints.SlackInterpretation.seqPoints_singleton`,
`UniformPoints.SlackInterpretation.seqPoints_cons_congr`, `UniformPoints.slackUniformPoints` (from
`UniformPoints/Slack.lean`); `UniformPoints.SlackInterpretation.Snake`,
`UniformPoints.SlackInterpretation.seqPoints_eq_points_par` (from
`UniformPoints/SlackSoundness.lean`); `UniformPoints.IsScalar`, `UniformPoints.IsScalar.add`,
`UniformPoints.IsScalar.noLiteralOn`, `UniformPoints.execute_add_of_noLiteralOn` (from
`UniformPoints/Execution.lean`); `UniformPoints.distinctLeaves_singleton` (from
`UniformPoints/Soundness.lean`); `UniformPoints.SlackInterpretation.BlockTests.tests`,
`UniformPoints.SlackInterpretation.BlockTests.execute_mem_sum_leafPoints_of_mem_seqPoints` (from
`UniformPoints/SlackBlockTests.lean`); `UniformPoints.IsScalar.nsmul`,
`UniformPoints.SlackInterpretation.BlockTests.exists_execute_add_linkSeries_of_switching` (from
`UniformPoints/LinkingComposites.lean`); `Configuration`, `Configuration.ind`,
`Configuration.mk_mul_mk`, `Configuration.mk_eq_mk`, `Configuration.one_def`,
`Configuration.mulRep` (from `Lists/ConfigurationAlgebra/Configuration.lean`); `CfgSeries`,
`CfgSeries.ext`, `CfgSeries.mul_apply`, `CfgSeries.one_apply_one`, `CfgSeries.one_apply_of_ne`,
`CfgSeries.smul_apply`, `CfgSeries.smul_mul'` (from `Lists/AtOne/Cfg/Product.lean`);
`CfgSeries.HasLiteral`, `CfgSeries.wire` (from `Lists/AtOne/Cfg/Logic/ProductModel.lean`);
`CfgSeries.AtomType`, `CfgSeries.AtomType.points`, `CfgSeries.AtomType.tests`,
`CfgSeries.AtomType.hasLiteral_points`, `CfgSeries.AtomType.hasLiteral_tests`,
`CfgSeries.AtomType.meet`, `CfgSeries.AtomType.leaf`, `CfgSeries.slackInterpretation`,
`CfgSeries.slackInterpretations`, `CfgSeries.snake_slackInterpretation`,
`CfgSeries.linkSeries_eq`, `CfgSeries.not_hasLiteral_smul_one`,
`CfgSeries.prod_wire_mem_slackUniformPoints` (from
`Lists/AtOne/Cfg/Logic/SlackInterpretations.lean`); `CfgMixNets.prod_wire_apply` (from
`Lists/AtOne/Cfg/Logic/LinkingSeries.lean`); `CfgMixNets.exists_isMixNet_of_uniform_eq_smul_one`
(from `Lists/AtOne/Cfg/Logic/Rescaling.lean`); `CfgMixNets.ladderPoint`,
`CfgMixNets.ladderInterpretation`, `CfgMixNets.ladderInterpretation_mem`,
`CfgMixNets.leafPoints_ladderInterpretation`, `CfgMixNets.exactLeafMeet_ladderInterpretation`,
`CfgMixNets.eq_one_of_mul_prod_ladderPoint_eq` (from `Lists/AtOne/Cfg/Logic/Ladders.lean`);
`CfgMixNets.floorTest`, `CfgMixNets.ladderBlockTests`, `CfgMixNets.tests_ladderBlockTests` (from
`Lists/AtOne/Cfg/Logic/LadderFloors.lean`); `Formula`, `Formula.tensors`,
`Formula.DistinctLeaves`, `Sequent.par`, `Sequent.leaves_par`, `Sequent.tensors`,
`Sequent.DistinctLeaves`, `IsLinking`, `IsLinking.card_filter_pos`, `IsMixNet`,
`IsMixNet.tensors_lt_card`, `IsMixNet.isProofNet_of_card_eq`,
`IsMixNet.exists_countedProofLinking`, `CountedProofLinking.card_eq`, `IsProofNet`, `Switching`,
`Switching.leftmost`, `Switching.blocks`, `Switching.root`, `Switching.root_mem_blocks` (from
`ProofNets/`).
Core declarations used: `Sign`, `Sign.flip`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u w

/-! ## Invertible configurations and series -/

namespace Configuration

variable {Sym : Type u}

/-- **Only `[ ]` divides `[ ]`**: if `K · K' = [ ]` then `K = [ ]`, as the product of two
configurations is the configuration of the concatenation of their lists, renamed apart, and only
the empty list is a variant of the empty list. -/
theorem eq_one_of_mul_eq_one {K K' : Configuration Sym} (h : K * K' = 1) : K = 1 := by
  induction K using ind with | h A => ?_
  induction K' using ind with | h B => ?_
  rw [mk_mul_mk, one_def, mk_eq_mk] at h
  obtain ⟨π, hπ⟩ := h
  have hlen := hπ.length_eq
  simp only [List.length_map, mulRep, List.length_append, List.length_nil] at hlen
  rw [one_def, List.eq_nil_of_length_eq_zero (by omega : A.length = 0)]

end Configuration

namespace AtOne

open UniformPoints (slackUniformPoints)
open scoped ENNReal Pointwise

namespace CfgSeries

variable {Sym : Type u}

/-! ## Smaller foci -/

namespace AtomType

variable {q q' : CfgSeries Sym → Prop} {o : Sym}

/-- **A type of an atom at a larger focus** (Paper III at main 53df42cb, the proof of Theorem
8.29 (LOG-468), item (2): "A type slack at a focus is slack at every larger one"): the same points
and tests, at a focus `q'` that accepts every outcome that `q` accepts. -/
def mono (A : AtomType q o) (h : ∀ Z, q Z → q' Z) : AtomType q' o where
  points := A.points
  tests := A.tests
  hasLiteral_points := A.hasLiteral_points
  hasLiteral_tests := A.hasLiteral_tests
  meet u hu x hx := h _ (A.meet u hu x hx)

/-- The series of a leaf of a type at a larger focus are those of the type. -/
theorem leaf_mono [DecidableEq Sym] (A : AtomType q o) (h : ∀ Z, q Z → q' Z) (l : Sym)
    (t : Sign) : (A.mono h).leaf l t = A.leaf l t := by
  cases t <;> rfl

end AtomType

/-- **The invertible series are the positive finite multiples of `[ ]`** (Paper III at main
53df42cb, the proof of Theorem 8.29 (LOG-468), item (2): "if `a · b = [ ]` for scalars `a` and `b`,
then `a` and `b` are positive finite multiples of `[ ]`"), for all series: if `a · b = [ ]`, then
`a = a([ ]) [ ]` with `0 < a([ ]) < ∞`. Only `[ ]` divides `[ ]`, so `a([ ]) b([ ]) = 1`, and at
`K ≠ [ ]`, `a(K) b([ ]) ≤ (a · b)(K) = 0`. -/
theorem eq_smul_one_of_mul_eq_one {a b : CfgSeries Sym} (h : a * b = 1) :
    a = a 1 • 1 ∧ a 1 ≠ 0 ∧ a 1 ≠ ⊤ := by
  have hab : (a * b) 1 = a 1 * b 1 := by
    rw [mul_apply]
    refine tsum_eq_single (⟨(1, 1), mul_one 1⟩ :
      {p : Configuration Sym × Configuration Sym // p.1 * p.2 = 1}) fun p hp => (hp ?_).elim
    obtain ⟨⟨K, K'⟩, hK⟩ := p
    obtain rfl : K = 1 := Configuration.eq_one_of_mul_eq_one hK
    obtain rfl : K' = 1 := Configuration.eq_one_of_mul_eq_one ((mul_comm K' 1).trans hK)
    rfl
  have h1 : a 1 * b 1 = 1 := by rw [← hab, h, one_apply_one]
  have hb0 : b 1 ≠ 0 := right_ne_zero_of_mul_eq_one h1
  refine ⟨CfgSeries.ext fun E => ?_, left_ne_zero_of_mul_eq_one h1, fun ha => ?_⟩
  · by_cases hE : E = 1
    · rw [hE, smul_apply, one_apply_one, mul_one]
    · rw [smul_apply, one_apply_of_ne hE, mul_zero]
      have hle : a E * b 1 ≤ (a * b) E := by
        rw [mul_apply]
        exact le_tsum (fun p : {p : Configuration Sym × Configuration Sym // p.1 * p.2 = E} =>
          a p.1.1 * b p.1.2) ⟨(E, 1), mul_one E⟩
      rw [h, one_apply_of_ne hE, nonpos_iff_eq_zero] at hle
      exact (mul_eq_zero.1 hle).resolve_right hb0
  · rw [ha, ENNReal.top_mul hb0] at h1
    exact ENNReal.top_ne_one h1

variable [DecidableEq Sym] {Atom : Type w} {s : Sym → Sign} {o : Sym} {atom : Sym → Atom}

/-- **The uniform points at a smaller focus** (Paper III at main 53df42cb, the proof of Theorem
8.29 (LOG-468), item (2): "maps do not depend on the focus, so the uniform points at a focus `φ`
are among those at each `=s` with `φ(s)`"): if `q` accepts every outcome that `q'` accepts, a
uniform point of a nonempty sequent at `q` is one at `q'`, as each interpretation at `q'` has the
points of the interpretation at `q` by the same types. The uniform points shrink as the focus
grows. -/
theorem slackUniformPoints_anti {q q' : CfgSeries Sym → Prop} (h : ∀ Z, q' Z → q Z)
    {G : Formula Sym} {Γ : List (Formula Sym)} :
    slackUniformPoints (slackInterpretations q s o atom) (G :: Γ) ⊆
      slackUniformPoints (slackInterpretations q' s o atom) (G :: Γ) := by
  rintro z hz _ ⟨A, rfl⟩
  have key : (slackInterpretation q s o atom fun a => (A a).mono h).seqPoints (G :: Γ) =
      (slackInterpretation q' s o atom A).seqPoints (G :: Γ) :=
    UniformPoints.SlackInterpretation.seqPoints_cons_congr
      (funext fun l => (A (atom l)).leaf_mono h l (s l))
      (funext fun l => (A (atom l)).leaf_mono h l (s l).flip) G Γ
  exact key ▸ hz _ ⟨fun a => (A a).mono h, rfl⟩

end CfgSeries

/-! ## The converse of Theorem 8.29(2) at two invertible scalars -/

namespace CfgMixNets

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type w} {q : CfgSeries Sym → Prop}
  {s : Sym → Sign} {o : Sym} {atom : Sym → Atom} {r r' : ℝ≥0∞}

omit [DecidableEq Sym] in
/-- **The weight of `c e^π` at `[ ]`**: for a linking `π`, `c e^π` has the weight `c` at the
empty configuration, as `e^π` has the weight `1` there (`prod_wire_apply`, with no wire). -/
theorem smul_prod_wire_apply_one {X : Finset Sym} {L : Finset (Sym × Sym)}
    (hL : IsLinking atom s X L) (c : ℝ≥0∞) : (c • ∏ p ∈ L, CfgSeries.wire p.1 p.2) 1 = c := by
  have h := prod_wire_apply hL fun _ => 0
  simp only [pow_zero, Finset.prod_const_one, Nat.factorial_zero, Nat.cast_one, inv_one] at h
  rw [CfgSeries.smul_apply, h, mul_one]

/-- **The converse of Theorem 8.29(2) at two invertible scalars**, one inclusion (Paper III at
main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (2): "If `s = μ[ ]` with `0 < μ < ∞`,
then also `f = μ^{1 - χ} e^{π'}`; [...] and `λ ≠ μ` gives `χ = 1`"), at every focus that accepts
`λ[ ]` and `μ[ ]`, `0 < λ, μ < ∞`, `λ ≠ μ`: a uniform point of `G, Γ` with distinct leaves is
`e^π` for a proof net `π` of the par of the sequent. By the converse of (3) at the smaller foci
`=λ[ ]` and `=μ[ ]`, it is `(λ⁻¹)^{|π| - t - 1} e^π` and `(μ⁻¹)^{|π'| - t - 1} e^{π'}` for mix
nets `π` and `π'`, with one pair per positive leaf each, so the weights at `[ ]` give
`|π| = t + 1`. -/
theorem exists_isProofNet_of_uniform_smul_ne (h0 : r ≠ 0) (htop : r ≠ ⊤) (hq : q (r • 1))
    (h0' : r' ≠ 0) (htop' : r' ≠ ⊤) (hq' : q (r' • 1)) (hne : r' ≠ r) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ)) :
    ∃ L : Finset (Sym × Sym), IsProofNet atom s (Sequent.par G Γ) L ∧
      f = ∏ p ∈ L, CfgSeries.wire p.1 p.2 := by
  obtain ⟨L, hL, rfl⟩ := exists_isMixNet_of_uniform_eq_smul_one h0 htop hd
    (CfgSeries.slackUniformPoints_anti (fun Z hZ => hZ ▸ hq) hf)
  obtain ⟨L', hL', hf'⟩ := exists_isMixNet_of_uniform_eq_smul_one h0' htop' hd
    (CfgSeries.slackUniformPoints_anti (fun Z hZ => hZ ▸ hq') hf)
  have hcard : L'.card = L.card := by
    rw [← hL.2.1.card_filter_pos, ← hL'.2.1.card_filter_pos]
  have hw := congrArg (fun g : CfgSeries Sym => g 1) hf'
  simp only [smul_prod_wire_apply_one hL.2.1, smul_prod_wire_apply_one hL'.2.1, hcard] at hw
  have hn : L.card - (Sequent.par G Γ).tensors - 1 = 0 := by
    by_contra hn
    exact hne (inv_inj.1 ((ENNReal.pow_right_strictMono hn).injective hw)).symm
  refine ⟨L, hL.isProofNet_of_card_eq (by have := hL.tensors_lt_card; omega), ?_⟩
  rw [hn, pow_zero, one_smul]

/-- **Theorem 8.29(2) at two invertible scalars, both inclusions** (Paper III at main 53df42cb,
Theorem 8.29 (LOG-468), item (2): "At a focus that accepts an invertible scalar `λ[ ]`,
`0 < λ < ∞`, and some other scalar, the uniform points of every sequent are exactly the series of
its proof nets"), at every focus that accepts `λ[ ]` and `μ[ ]`, `0 < λ, μ < ∞`, `λ ≠ μ`, for
sequents `G, Γ` with distinct leaves, in one set of symbols: the uniform points are exactly the
series `e^π` for the proof nets `π` of the par of the sequent. The inclusion from nets, at every
focus, is `CfgSeries.prod_wire_mem_slackUniformPoints`. -/
theorem mem_slackUniformPoints_iff_isProofNet_of_smul_ne (h0 : r ≠ 0) (htop : r ≠ ⊤)
    (hq : q (r • 1)) (h0' : r' ≠ 0) (htop' : r' ≠ ⊤) (hq' : q (r' • 1)) (hne : r' ≠ r)
    {G : Formula Sym} {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ))
    {f : CfgSeries Sym} :
    Additive.ofMul f ∈ slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ) ↔
      ∃ L : Finset (Sym × Sym), IsProofNet atom s (Sequent.par G Γ) L ∧
        f = ∏ p ∈ L, CfgSeries.wire p.1 p.2 := by
  refine ⟨exists_isProofNet_of_uniform_smul_ne h0 htop hq h0' htop' hq' hne hd, ?_⟩
  rintro ⟨L, hL, rfl⟩ T hT
  have hT' := CfgSeries.prod_wire_mem_slackUniformPoints hL T hT
  rwa [T.seqPoints_singleton, ← T.seqPoints_eq_points_par hd] at hT'

/-! ## The ladder case and Theorem 8.29(2) -/

/-- **The sums of leaf points of the ladder** over a finite set `b` of leaves are the products
`∏_{l ∈ b} p_{k_l}` of leaf points of the ladder (the model's sum is the product). -/
theorem exists_eq_prod_ladderPoint {σ : CfgSeries Sym}
    (hσ : ∀ a t, ¬CfgSeries.HasLiteral σ a t) {hqσ : q σ} {b : Finset Sym}
    {u : Additive (CfgSeries Sym)}
    (hu : u ∈ ∑ l ∈ b, (ladderInterpretation hσ q s o atom hqσ).leafPoints l) :
    ∃ k : Sym → ℤ, u = Additive.ofMul (∏ l ∈ b, ladderPoint σ o l (s l) (k l)) := by
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum b _ u).1 hu
  have h : ∀ l ∈ b, ∃ P, Additive.ofMul (ladderPoint σ o l (s l) P) = g l := fun l hl => by
    have h' := hg hl
    rw [leafPoints_ladderInterpretation] at h'
    exact h'
  choose! k hk using h
  refine ⟨k, ?_⟩
  rw [ofMul_prod]
  exact Finset.sum_congr rfl fun l hl => (hk l hl).symm

/-- **The ladder case** (Paper III at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item
(2): "the composite is `s^{χ - 1} p_{P_o}`, and `λ^{1 - χ} s^{χ - 1} p_{P_o}` must be a point
`p_j`: the codes give `j = P_o`, and the weight at a `T ≥ j` gives `λ^{1 - χ} s^{χ - 1} = [ ]`"):
for a series `c` without literals and a mix net `π` of the par of `G, Γ` with
`|π| = t + n + 1`, `t` its number of tensors, if `c^n e^π` is a point of the sequent in the
ladder interpretation, then `c^n σ^n = [ ]`. At the root block `b` of the leftmost switching,
with the block tests with the floor `0` at the other blocks, (B2) makes the composite a product
of leaf points over `b`; the composite law, for a proof of `π` with its `n` counted mix rules,
makes it `c^n σ^n` times another such product; and the extraction gives `c^n σ^n = [ ]`. -/
theorem pow_mul_pow_eq_one_of_mem_seqPoints {σ : CfgSeries Sym}
    (hσ : ∀ a t, ¬CfgSeries.HasLiteral σ a t) {hqσ : q σ} {c : CfgSeries Sym}
    (hc : ∀ a t, ¬CfgSeries.HasLiteral c a t) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {L : Finset (Sym × Sym)}
    (hL : IsMixNet atom s (Sequent.par G Γ) L) {n : ℕ}
    (hn : L.card = (Sequent.par G Γ).tensors + n + 1)
    (hf : Additive.ofMul (c ^ n * ∏ p ∈ L, CfgSeries.wire p.1 p.2) ∈
      (ladderInterpretation hσ q s o atom hqσ).seqPoints (G :: Γ)) :
    c ^ n * σ ^ n = 1 := by
  obtain ⟨m, hm⟩ := hL.exists_countedProofLinking
  have hF : (Sequent.par G Γ).DistinctLeaves := hL.1
  have hcard := hm.card_eq (UniformPoints.distinctLeaves_singleton hF)
  simp only [Sequent.tensors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hcard
  have hmn : m = n := by omega
  subst hmn
  set X := ladderBlockTests hσ q s o atom hqσ
  set w := Switching.leftmost (Sequent.par G Γ)
  have hb := w.root_mem_blocks
  have hy : (∑ b' ∈ w.blocks.erase w.root, Additive.ofMul (floorTest σ o s b' 0)) ∈
      ∑ b' ∈ w.blocks.erase w.root, X.tests b' :=
    Set.finsetSum_mem_finsetSum _ _ _ fun b' _ => by
      rw [tests_ladderBlockTests]
      exact ⟨0, rfl⟩
  have hT : (ladderInterpretation hσ q s o atom hqσ).Snake atom :=
    CfgSeries.snake_slackInterpretation _
  have hσ' : UniformPoints.IsScalar (Additive.ofMul σ) := hσ
  have hc' : UniformPoints.IsScalar (Additive.ofMul c) := hc
  obtain ⟨u, hu, hcomp⟩ := X.exists_execute_add_linkSeries_of_switching hT hσ'
    (exactLeafMeet_ladderInterpretation hσ q s o atom hqσ) hm hF w hb hy
  rw [Sequent.leaves_par] at hcomp
  have hB2 := X.execute_mem_sum_leafPoints_of_mem_seqPoints hd w hb hy hf
  rw [ofMul_mul, ofMul_pow, ← CfgSeries.linkSeries_eq, add_left_comm,
    UniformPoints.execute_add_of_noLiteralOn _ _ ((hc'.nsmul m).noLiteralOn _), hcomp] at hB2
  obtain ⟨k, rfl⟩ := exists_eq_prod_ladderPoint hσ hu
  obtain ⟨j, hj⟩ := exists_eq_prod_ladderPoint hσ hB2
  have hmul : c ^ m * σ ^ m * ∏ l ∈ w.root, ladderPoint σ o l (s l) (k l) =
      ∏ l ∈ w.root, ladderPoint σ o l (s l) (j l) := by
    have h' := congrArg Additive.toMul hj
    simp only [toMul_add, toMul_nsmul, toMul_ofMul] at h'
    rw [mul_assoc]
    exact h'
  have hsc : UniformPoints.IsScalar (m • Additive.ofMul c + m • Additive.ofMul σ) :=
    (hc'.nsmul m).add (hσ'.nsmul m)
  exact (eq_one_of_mul_prod_ladderPoint_eq hσ hsc hmul).1

/-- **The converse of Theorem 8.29(2)**, one inclusion (Paper III at main 53df42cb, the proof of
Theorem 8.29 (LOG-468), item (2), with the ladder), at every focus that accepts `λ[ ]`,
`0 < λ < ∞`, and another scalar `σ`, a series without literals: a uniform point of `G, Γ` with
distinct leaves is `e^π` for a proof net `π` of the par of the sequent. By the converse of (3) at
the smaller focus `=λ[ ]`, it is `(λ⁻¹)^n e^π` for a mix net `π`, `n = |π| - t - 1`; in the ladder
interpretation, `(λ⁻¹[ ])^n σ^n = [ ]`; if `n ≥ 1`, `σ` is invertible, so `σ = μ[ ]` with
`0 < μ < ∞`, and `(λ⁻¹ μ)^n = 1` gives `μ = λ`, which is excluded; so `n = 0`, `χ = 1`, and a mix
net with `χ = 1` is a proof net. -/
theorem exists_isProofNet_of_uniform (h0 : r ≠ 0) (htop : r ≠ ⊤) (hq : q (r • 1))
    {σ : CfgSeries Sym} (hσ : ∀ a t, ¬CfgSeries.HasLiteral σ a t) (hqσ : q σ)
    (hne : σ ≠ r • 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ)) :
    ∃ L : Finset (Sym × Sym), IsProofNet atom s (Sequent.par G Γ) L ∧
      f = ∏ p ∈ L, CfgSeries.wire p.1 p.2 := by
  obtain ⟨L, hL, hfL⟩ := exists_isMixNet_of_uniform_eq_smul_one h0 htop hd
    (CfgSeries.slackUniformPoints_anti (fun Z hZ => hZ ▸ hq) hf)
  have ht := hL.tensors_lt_card
  set n := L.card - (Sequent.par G Γ).tensors - 1 with hn
  have hcard : L.card = (Sequent.par G Γ).tensors + n + 1 := by omega
  have hpow : (r⁻¹) ^ n • ∏ p ∈ L, CfgSeries.wire p.1 p.2 =
      (r⁻¹ • (1 : CfgSeries Sym)) ^ n * ∏ p ∈ L, CfgSeries.wire p.1 p.2 := by
    rw [smul_pow, one_pow, CfgSeries.smul_mul', one_mul]
  have hpt := hf _ (ladderInterpretation_mem hσ q s o atom hqσ)
  rw [hfL, hpow] at hpt
  have hone := pow_mul_pow_eq_one_of_mem_seqPoints hσ
    (fun a t => CfgSeries.not_hasLiteral_smul_one r⁻¹ a t) hd hL hcard hpt
  have hn0 : n = 0 := by
    by_contra hn0
    have h1 : σ * (σ ^ (n - 1) * (r⁻¹ • (1 : CfgSeries Sym)) ^ n) = 1 := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0), mul_comm]
      exact hone
    obtain ⟨hσμ, -, -⟩ := CfgSeries.eq_smul_one_of_mul_eq_one h1
    set μ := σ 1 with hμ
    rw [hσμ, smul_pow, smul_pow, one_pow, CfgSeries.smul_mul', one_mul, smul_smul] at hone
    have hw := congrArg (fun x : CfgSeries Sym => x 1) hone
    simp only [CfgSeries.smul_apply, CfgSeries.one_apply_one, mul_one] at hw
    rw [← mul_pow] at hw
    have hr : r⁻¹ * μ = 1 :=
      (ENNReal.pow_right_strictMono hn0).injective (hw.trans (one_pow n).symm)
    have hμr : μ = r := by
      calc μ = r * r⁻¹ * μ := by rw [ENNReal.mul_inv_cancel h0 htop, one_mul]
        _ = r := by rw [mul_assoc, hr, mul_one]
    exact hne (hσμ.trans (congrArg (fun x => x • (1 : CfgSeries Sym)) hμr))
  refine ⟨L, hL.isProofNet_of_card_eq (by omega), ?_⟩
  rw [hfL, hn0, pow_zero, one_smul]

/-- **Theorem 8.29(2), both inclusions** (Paper III at main 53df42cb, Theorem 8.29 (LOG-468),
item (2): "At a focus that accepts an invertible scalar `λ[ ]`, `0 < λ < ∞`, and some other
scalar, the uniform points of every sequent are exactly the series of its proof nets"), at every
focus that accepts `λ[ ]`, `0 < λ < ∞`, and another scalar `σ`, a series without literals, for
sequents `G, Γ` with distinct leaves, in one set of symbols: the uniform points are exactly the
series `e^π` for the proof nets `π` of the par of the sequent. The inclusion from nets, at every
focus, is `CfgSeries.prod_wire_mem_slackUniformPoints`. -/
theorem mem_slackUniformPoints_iff_isProofNet (h0 : r ≠ 0) (htop : r ≠ ⊤) (hq : q (r • 1))
    {σ : CfgSeries Sym} (hσ : ∀ a t, ¬CfgSeries.HasLiteral σ a t) (hqσ : q σ)
    (hne : σ ≠ r • 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym} :
    Additive.ofMul f ∈ slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ) ↔
      ∃ L : Finset (Sym × Sym), IsProofNet atom s (Sequent.par G Γ) L ∧
        f = ∏ p ∈ L, CfgSeries.wire p.1 p.2 := by
  refine ⟨exists_isProofNet_of_uniform h0 htop hq hσ hqσ hne hd, ?_⟩
  rintro ⟨L, hL, rfl⟩ T hT
  have hT' := CfgSeries.prod_wire_mem_slackUniformPoints hL T hT
  rwa [T.seqPoints_singleton, ← T.seqPoints_eq_points_par hd] at hT'

end CfgMixNets

end AtOne

end Contraction
