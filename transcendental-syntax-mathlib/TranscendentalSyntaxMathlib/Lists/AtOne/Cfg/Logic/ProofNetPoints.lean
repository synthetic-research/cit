import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.Rescaling

/-!
# Theorem 8.29(2) at a focus with two invertible scalars

Paper III (Logic) at main 53df42cb, Theorem 8.29 (LOG-468), item (2): "At a focus that accepts an
invertible scalar `λ[ ]`, `0 < λ < ∞`, and some other scalar, the uniform points of every sequent
are exactly the series of its proof nets", and its proof, `app-proofs-configurations.tex`: "A type
slack at a focus is slack at every larger one, and maps do not depend on the focus, so the uniform
points at a focus `φ` are among those at each `=s` with `φ(s)`. [...] If `s = μ[ ]` with
`0 < μ < ∞`, then also `f = μ^{1 - χ} e^{π'}`; the linking is read off the support, so `π' = π`,
and `λ ≠ μ` gives `χ = 1`." Read in one set of symbols, for the interpretations of Definition 8.17
with every atom on one symbol (`CfgSeries.slackInterpretations`), in the model of
`ProductModel.lean`.

* **The types do not depend on the focus** (`UniformPoints.SlackInterpretation.type_congr`,
  `UniformPoints.SlackInterpretation.seqPoints_cons_congr`): over every model of the rules, two
  interpretations, at any two foci, with the same points and tests at the leaves have the same
  points and tests at every formula, and the same points of every nonempty sequent.
* **Smaller foci** (`CfgSeries.AtomType.mono`, `CfgSeries.AtomType.leaf_mono`,
  `CfgSeries.slackUniformPoints_mono`): a type of an atom at a focus is one at every focus that
  accepts the outcomes the first accepts, with the same points and tests; so a uniform point of a
  nonempty sequent at a focus is one at every focus whose outcomes the first accepts, at `=λ[ ]`
  when the first accepts `λ[ ]`.
* **The weight at `[ ]`** (`CfgMixNets.smul_prod_wire_apply_one`): for a linking `π`, `c e^π`
  has the weight `c` at `[ ]`, as `e^π` has the weight `1` there.
* **The converse of Theorem 8.29(2) at two invertible scalars**
  (`CfgMixNets.exists_isProofNet_of_uniform_smul_ne`): one inclusion, at every focus that accepts
  `λ[ ]` and `μ[ ]`, `0 < λ, μ < ∞`, `λ ≠ μ`: a uniform point of `G, Γ` with distinct leaves is
  `e^π` for a proof net `π` of the par of the sequent. By the converse of (3) at `=λ[ ]` and at
  `=μ[ ]`, it is `(λ⁻¹)^{|π| - t - 1} e^π` and `(μ⁻¹)^{|π'| - t - 1} e^{π'}` for mix nets `π` and
  `π'` of the par, `t` its number of tensors; `|π| = |π'|`, as a linking has one pair per positive
  leaf, so the weights at `[ ]` give `|π| = t + 1`, `χ = 1`, and a mix net with `χ = 1` is a
  proof net (`IsMixNet.isProofNet_of_card_eq`).
* **Theorem 8.29(2) at two invertible scalars**
  (`CfgMixNets.mem_slackUniformPoints_iff_isProofNet_of_smul_ne`): both inclusions, for nonempty
  sequents with distinct leaves; the inclusion from nets, at every focus, is
  `CfgSeries.prod_wire_mem_slackUniformPoints`.

Two differences from the paper's proof: (a1) the paper reads `π' = π` off the support; here the
weights at `[ ]` are compared, with `|π| = |π'|` from one pair per positive leaf; (a2) "`χ = 1`, so
`π` is a proof net" goes through the count of the mix rules of a proof of the mix net, which
exists by Fleury and Retoré's theorem, as in the inclusion from nets. The readings of steps (S1)
to (S5) and of the rescaling apply: one set of symbols, every atom on one symbol, and sequents
with distinct leaves, through the par of the sequent; nonempty sequents are the paper's own scope.
The converse at a focus that accepts `λ[ ]` and another scalar but no `μ[ ]` with `0 < μ < ∞`,
`μ ≠ λ`, the paper's ladder, is not here. The declarations of the converse are in the namespace
`CfgMixNets` of the converse of Theorem 8.29(3).

Package declarations used: `UniformPoints.OneSetExecution` (from
`UniformPoints/Execution.lean`); `UniformPoints.seqTestsOf` (from `UniformPoints/Sequents.lean`);
`UniformPoints.SlackInterpretation`, `UniformPoints.SlackInterpretation.leafPoints`,
`UniformPoints.SlackInterpretation.leafTests`, `UniformPoints.SlackInterpretation.type`,
`UniformPoints.SlackInterpretation.points`, `UniformPoints.SlackInterpretation.tests`,
`UniformPoints.SlackInterpretation.seqTests`, `UniformPoints.SlackInterpretation.seqPoints`,
`UniformPoints.SlackInterpretation.seqPoints_singleton`, `UniformPoints.slackUniformPoints` (from
`UniformPoints/Slack.lean`); `UniformPoints.SlackInterpretation.seqPoints_eq_points_par` (from
`UniformPoints/SlackSoundness.lean`); `CfgSeries`, `CfgSeries.smul_apply` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.wire` (from `Lists/AtOne/Cfg/Logic/ProductModel.lean`);
`CfgSeries.AtomType`, `CfgSeries.AtomType.points`, `CfgSeries.AtomType.tests`,
`CfgSeries.AtomType.hasLiteral_points`, `CfgSeries.AtomType.hasLiteral_tests`,
`CfgSeries.AtomType.meet`, `CfgSeries.AtomType.leaf`, `CfgSeries.slackInterpretation`,
`CfgSeries.slackInterpretations`, `CfgSeries.prod_wire_mem_slackUniformPoints` (from
`Lists/AtOne/Cfg/Logic/SlackInterpretations.lean`); `CfgMixNets.prod_wire_apply` (from
`Lists/AtOne/Cfg/Logic/LinkingSeries.lean`); `CfgMixNets.exists_isMixNet_of_uniform_eq_smul_one`
(from `Lists/AtOne/Cfg/Logic/Rescaling.lean`); `Formula`, `Formula.tensors`, `Sequent.par`,
`Sequent.DistinctLeaves`, `IsLinking`, `IsLinking.card_filter_pos`, `IsMixNet`,
`IsMixNet.tensors_lt_card`, `IsMixNet.isProofNet_of_card_eq`, `IsProofNet` (from `ProofNets/`).
Core declarations used: `Sign`, `Sign.flip`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u v w

/-! ## The types do not depend on the focus -/

namespace UniformPoints.SlackInterpretation

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]
  [DecidableEq Sym] {s : Sym → Sign} {q q' : Ser → Prop}

/-- **The types of the formulas do not depend on the focus** (Paper III at main 53df42cb, the
proof of Theorem 8.29 (LOG-468), item (2): "maps do not depend on the focus"): two
interpretations, at any two foci, with the same points and tests at the leaves give every formula
the same points and tests. -/
theorem type_congr {T : SlackInterpretation q s} {T' : SlackInterpretation q' s}
    (hp : T.leafPoints = T'.leafPoints) (ht : T.leafTests = T'.leafTests) :
    ∀ F : Formula Sym, T.type F = T'.type F
  | .leaf a => by simp only [type, hp, ht]
  | .tensor G H => by simp only [type, type_congr hp ht G, type_congr hp ht H]
  | .par G H => by simp only [type, type_congr hp ht G, type_congr hp ht H]

/-- **The points of a nonempty sequent do not depend on the focus**: two interpretations, at any
two foci, with the same points and tests at the leaves have the same points of every nonempty
sequent, as only the points of the empty sequent are asked to be accepted by the focus. -/
theorem seqPoints_cons_congr {T : SlackInterpretation q s} {T' : SlackInterpretation q' s}
    (hp : T.leafPoints = T'.leafPoints) (ht : T.leafTests = T'.leafTests) (G : Formula Sym)
    (Γ : List (Formula Sym)) : T.seqPoints (G :: Γ) = T'.seqPoints (G :: Γ) := by
  have hpts : T.points = T'.points := funext fun F => congrArg Prod.fst (type_congr hp ht F)
  have htst : T.seqTests = T'.seqTests := funext fun Δ => by
    show seqTestsOf T.tests Δ = seqTestsOf T'.tests Δ
    rw [show T.tests = T'.tests from funext fun F => congrArg Prod.snd (type_congr hp ht F)]
  ext z
  constructor
  · rintro ⟨hl, -, hz⟩
    rw [hpts, htst] at hz
    exact ⟨hl, fun h => absurd h (List.cons_ne_nil G Γ), hz⟩
  · rintro ⟨hl, -, hz⟩
    rw [← hpts, ← htst] at hz
    exact ⟨hl, fun h => absurd h (List.cons_ne_nil G Γ), hz⟩

end UniformPoints.SlackInterpretation

namespace AtOne

open UniformPoints (slackUniformPoints)
open scoped ENNReal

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

variable [DecidableEq Sym] {Atom : Type w} {s : Sym → Sign} {o : Sym} {atom : Sym → Atom}

/-- **The uniform points at a smaller focus** (Paper III at main 53df42cb, the proof of Theorem
8.29 (LOG-468), item (2): "maps do not depend on the focus, so the uniform points at a focus `φ`
are among those at each `=s` with `φ(s)`"): if `q` accepts every outcome that `q'` accepts, a
uniform point of a nonempty sequent at `q` is one at `q'`, as each interpretation at `q'` has the
points of the interpretation at `q` by the same types. -/
theorem slackUniformPoints_mono {q q' : CfgSeries Sym → Prop} (h : ∀ Z, q' Z → q Z)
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
    (CfgSeries.slackUniformPoints_mono (fun Z hZ => hZ ▸ hq) hf)
  obtain ⟨L', hL', hf'⟩ := exists_isMixNet_of_uniform_eq_smul_one h0' htop' hd
    (CfgSeries.slackUniformPoints_mono (fun Z hZ => hZ ▸ hq') hf)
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

end CfgMixNets

end AtOne

end Contraction
