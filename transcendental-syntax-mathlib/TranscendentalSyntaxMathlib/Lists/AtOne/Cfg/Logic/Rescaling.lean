import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.CycleTests
import TranscendentalSyntaxMathlib.UniformPoints.SlackRescaling

/-!
# The rescaling over `Kar(Cfg)`, and the converse of Theorem 8.29(3) at `=λ[ ]`

Paper III (Logic) at main 53df42cb, Theorem 8.29 (LOG-468), item (3): "At the focus `=λ[ ]`,
`0 < λ < ∞`, the uniform points of a sequent are exactly the series `λ^{1 - χ} e^π`, for `π` a mix
net, where `χ` is the number of axiom links of `π` minus the number of tensors of the sequent",
and its proof at `=λ[ ]`, `app-proofs-configurations.tex`: "Send an interpretation `I` at
`=λ[ ]` to the interpretation `I'` at `=[ ]` with the same points and the tests divided by `λ`
[...] So the uniform points at `=λ[ ]` are `λ^{1 - χ}` times those at `=[ ]`". Read in one set of
symbols, for the interpretations of Definition 8.17 with every atom on one symbol
(`CfgSeries.slackInterpretations`), in the model of `ProductModel.lean`, through the rescaling of
`UniformPoints/SlackRescaling.lean`.

* **Rescaled atoms** (`CfgSeries.AtomType.smulTests`): the type of an atom with its tests
  multiplied by `c`, at a focus that accepts `c` times every outcome that the first focus accepts:
  with `c = λ⁻¹` from `=λ[ ]` to `=[ ]`, the paper's map, and with `c = λ` back.
* **The scalar `λ[ ]`** (`CfgSeries.smulUnit`, `CfgSeries.nsmul_vadd_ofMul`,
  `CfgSeries.zsmul_smulUnit_vadd`): for `0 < λ < ∞`, `λ[ ]` is an additive unit of the series
  under the product, with the inverse `λ⁻¹[ ]`, and moving a series by `n` times it, `n ∈ ℤ`,
  multiplies the series by `λ^n`.
* **Rescaled interpretations** (`CfgSeries.relabel_smul`, `CfgSeries.image_relabel_smul`,
  `CfgSeries.isRescaling_slackInterpretation`): when the types of the atoms have the points and
  `λ` times the tests of others, the interpretation rescales the other by `λ[ ]`
  (`UniformPoints.SlackInterpretation.IsRescaling`), as the renaming to a leaf commutes with the
  product by `λ`.
* **The rescaling** (`CfgSeries.mem_slackUniformPoints_iff_smul`,
  `CfgSeries.mem_slackUniformPoints_eq_smul_one_iff_smul`): at every focus `q`, a series is a
  uniform point of a sequent `G, Γ` with distinct leaves exactly when `λ^{-c}` times it is a
  uniform point at the focus that accepts `Z` when `q` accepts `λ Z`, where `c` is the exponent of
  the par of the sequent (`UniformPoints.scaleExponent`). For `q` the focus `=λ[ ]` that focus is
  `=[ ]`: the paper's "the uniform points at `=λ[ ]` are `λ^{1 - χ}` times those at `=[ ]`". This
  relates the uniform points at two foci; it does not by itself describe them by mix nets.
* **The converse** (`CfgMixNets.exists_isMixNet_of_uniform_smul`,
  `CfgMixNets.exists_isMixNet_of_uniform_eq_smul_one`): one inclusion, at every focus that accepts
  `λ[ ]` and accepts no outcome of weight `∞` at `[ ]`: a uniform point of `G, Γ` with distinct
  leaves is `λ^{1 - χ} e^π`, written `(λ⁻¹)^{|π| - t - 1} e^π`, for a mix net `π` of the par of
  the sequent, with `t` tensors. The rescaling takes the point to the focus that accepts `Z` when
  the first accepts `λ Z`, which accepts `[ ]` and no outcome of weight `∞` at `[ ]`; there step
  (S5) (`CfgMixNets.exists_isMixNet_of_uniform`) makes `λ^{-c}` times the point `e^π` for a mix
  net `π`; `c = 1 - χ`, as `π` has one pair per positive leaf
  (`UniformPoints.scaleExponent_eq_of_isLinking`), and `χ ≥ 1` by the count of mix rules
  (`IsMixNet.tensors_lt_card`).
* **Theorem 8.29(3) at `=λ[ ]`** (`CfgMixNets.mem_slackUniformPoints_eq_smul_one_iff`): at the
  paper's focus `=λ[ ]`, both inclusions: the uniform points of a nonempty sequent with distinct
  leaves are exactly the series `(λ⁻¹)^{|π| - t - 1} e^π` for the mix nets `π` of the par of the
  sequent; the other inclusion is `CfgSeries.smul_prod_wire_mem_slackUniformPoints`.

Six differences from the paper's proof: (i) the rescaling holds at every focus `q`, between `q`
and the focus that accepts `Z` when `q` accepts `λ Z`, and the converse at every focus that
accepts `λ[ ]` and no outcome of weight `∞` at `[ ]`, the paper's `=λ[ ]` among them; (ii) both
the paper's map, the tests divided by `λ`, and its inverse, the tests multiplied by `λ`, so that
the uniform points at the two foci correspond; (iii) the rescaling of the types of formulas holds
over every model of the rules; (iv) `c` is one plus the number of tensors minus the number of
positive leaves, and a linking has one pair per positive leaf, in place of the paper's count of
leaves, tensors and pars; (v) `λ^{1 - χ}` is written `(λ⁻¹)^{|π| - t - 1}`, with `χ ≥ 1` by the
count of mix rules, as in the inclusion from nets; (vi) the reading of steps (S1) to (S5): one set
of symbols, every atom on one symbol, and sequents with distinct leaves, through the par of the
sequent; nonempty sequents are the paper's own scope. The declarations of the converse are in
the namespace `CfgMixNets` of the converse of Theorem 8.29(3).

Package declarations used: `CfgSeries`, `CfgSeries.smul_apply`, `CfgSeries.one_apply_one`,
`CfgSeries.smul_mul'`, `CfgSeries.mul_smul'`, `CfgSeries.pushforward_smul` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.expect_smul` (from
`Lists/AtOne/Cfg/Expectation.lean`); `CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`);
`CfgSeries.wire` (from `Lists/AtOne/Cfg/Logic/ProductModel.lean`); `CfgSeries.AtomType`,
`CfgSeries.AtomType.points`, `CfgSeries.AtomType.tests`, `CfgSeries.AtomType.hasLiteral_points`,
`CfgSeries.AtomType.hasLiteral_tests`, `CfgSeries.AtomType.meet`, `CfgSeries.AtomType.leaf`,
`CfgSeries.AtomType.side`, `CfgSeries.slackInterpretation`, `CfgSeries.slackInterpretations`,
`CfgSeries.isScalar_smul_one`, `CfgSeries.smul_prod_wire_mem_slackUniformPoints` (from
`Lists/AtOne/Cfg/Logic/SlackInterpretations.lean`); `CfgMixNets.exists_isMixNet_of_uniform` (from
`Lists/AtOne/Cfg/Logic/CycleTests.lean`); `UniformPoints.scaleExponent`,
`UniformPoints.scaleExponent_eq_of_isLinking`, `UniformPoints.SlackInterpretation.IsRescaling`,
`UniformPoints.slackUniformPoints_eq_vadd` (from `UniformPoints/SlackRescaling.lean`);
`UniformPoints.SlackInterpretation.seqPoints_singleton`, `UniformPoints.slackUniformPoints` (from
`UniformPoints/Slack.lean`); `UniformPoints.SlackInterpretation.seqPoints_eq_points_par` (from
`UniformPoints/SlackSoundness.lean`); `Formula`, `Formula.tensors`, `Sequent.par`,
`Sequent.DistinctLeaves`, `IsMixNet`, `IsMixNet.tensors_lt_card` (from `ProofNets/`). Core
declarations used: `Sign`, `Sign.pos`, `Sign.neg`, `Sign.flip`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open UniformPoints (slackUniformPoints scaleExponent)
open scoped ENNReal Pointwise

universe u w

namespace CfgSeries

variable {Sym : Type u}

/-! ## Rescaled atoms -/

namespace AtomType

variable {q q' : CfgSeries Sym → Prop} {o : Sym}

/-- **The type of an atom with its tests multiplied by `c`** (Paper III at main 53df42cb, the
proof of Theorem 8.29 (LOG-468), item (3) at `=λ[ ]`: "with the same points and the tests divided
by `λ`", for `c = λ⁻¹`): a type at a focus `q'` that accepts `c` times every outcome that `q`
accepts, as each test meets each point in `c` times the outcome of the original test. -/
noncomputable def smulTests (A : AtomType q o) (c : ℝ≥0∞) (h : ∀ Z, q Z → q' (c • Z)) :
    AtomType q' o where
  points := A.points
  tests := (c • ·) '' A.tests
  hasLiteral_points := A.hasLiteral_points
  hasLiteral_tests := by
    rintro _ ⟨x, hx, rfl⟩ a s' ⟨D, hD, hp⟩
    refine A.hasLiteral_tests x hx a s' ⟨D, fun h0 => hD ?_, hp⟩
    show (c • x) D = 0
    rw [smul_apply, h0, mul_zero]
  meet := by
    rintro u hu _ ⟨x, hx, rfl⟩
    rw [mul_smul', expect_smul]
    exact h _ (A.meet u hu x hx)

end AtomType

/-! ## The scalar `λ[ ]` -/

/-- Relabelling commutes with the product by a scalar. -/
theorem relabel_smul (ρ : Sym → Sym) (c : ℝ≥0∞) (σ : CfgSeries Sym) :
    relabel ρ (c • σ) = c • relabel ρ σ :=
  pushforward_smul _ c σ

variable {r : ℝ≥0∞}

/-- **The invertible scalar `λ[ ]`**, for `0 < λ < ∞`: an additive unit of the series under the
product, whose inverse is `λ⁻¹[ ]`. -/
noncomputable def smulUnit (h0 : r ≠ 0) (htop : r ≠ ⊤) : AddUnits (Additive (CfgSeries Sym)) where
  val := Additive.ofMul (r • 1)
  neg := Additive.ofMul (r⁻¹ • 1)
  val_neg := by
    show Additive.ofMul (r • (1 : CfgSeries Sym) * r⁻¹ • 1) = Additive.ofMul 1
    rw [smul_mul', one_mul, smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
  neg_val := by
    show Additive.ofMul (r⁻¹ • (1 : CfgSeries Sym) * r • 1) = Additive.ofMul 1
    rw [smul_mul', one_mul, smul_smul, ENNReal.inv_mul_cancel h0 htop, one_smul]

/-- Moving a series by `k` times a unit whose value is `c[ ]` multiplies it by `c^k`. -/
theorem nsmul_vadd_ofMul {w : AddUnits (Additive (CfgSeries Sym))} {c : ℝ≥0∞}
    (hw : (w : Additive (CfgSeries Sym)) = Additive.ofMul (c • 1)) (k : ℕ) (f : CfgSeries Sym) :
    (k • w) +ᵥ Additive.ofMul f = Additive.ofMul (c ^ k • f) := by
  rw [AddUnits.vadd_def, vadd_eq_add, AddUnits.val_nsmul_eq_nsmul_val, hw, ← ofMul_pow,
    ← ofMul_mul, smul_pow, one_pow, smul_mul', one_mul]

/-- **Moving by `n` times `λ[ ]` multiplies by `λ^n`**, for every integer `n`. -/
theorem zsmul_smulUnit_vadd (h0 : r ≠ 0) (htop : r ≠ ⊤) (n : ℤ) (f : CfgSeries Sym) :
    (n • (smulUnit h0 htop : AddUnits (Additive (CfgSeries Sym)))) +ᵥ Additive.ofMul f =
      Additive.ofMul (r ^ n • f) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast]
    exact nsmul_vadd_ofMul rfl k f
  | negSucc k =>
    rw [negSucc_zsmul, ← neg_nsmul, zpow_negSucc, ENNReal.inv_pow]
    exact nsmul_vadd_ofMul rfl (k + 1) f

/-! ## Rescaled interpretations -/

variable [DecidableEq Sym] {Atom : Type w} {s : Sym → Sign} {o : Sym} {atom : Sym → Atom}

/-- The series of a leaf `l` renamed from `λ` times a set are those renamed from the set, moved by
`λ[ ]`. -/
theorem image_relabel_smul (h0 : r ≠ 0) (htop : r ≠ ⊤) (l : Sym) (X : Set (CfgSeries Sym)) :
    (fun σ => Additive.ofMul (relabel (Equiv.swap o l) σ)) '' ((r • ·) '' X) =
      (smulUnit h0 htop : AddUnits (Additive (CfgSeries Sym))) +ᵥ
        (fun σ => Additive.ofMul (relabel (Equiv.swap o l) σ)) '' X := by
  rw [← Set.image_vadd, Set.image_image, Set.image_image]
  refine Set.image_congr fun σ _ => ?_
  rw [AddUnits.vadd_def, vadd_eq_add, relabel_smul]
  show Additive.ofMul (r • relabel (Equiv.swap o l) σ) =
    Additive.ofMul (r • (1 : CfgSeries Sym) * relabel (Equiv.swap o l) σ)
  rw [smul_mul', one_mul]

/-- **The interpretations of Definition 8.17 rescale** (Paper III at main 53df42cb, the proof of
Theorem 8.29 (LOG-468), item (3) at `=λ[ ]`): if the types `A` of the atoms have the points of the
types `A'` and `λ` times their tests, the interpretation by `A` rescales the one by `A'` by
`λ[ ]`, at any two foci. -/
theorem isRescaling_slackInterpretation {q q' : CfgSeries Sym → Prop} (h0 : r ≠ 0)
    (htop : r ≠ ⊤) {A : Atom → AtomType q o} {A' : Atom → AtomType q' o}
    (hp : ∀ a, (A a).points = (A' a).points) (ht : ∀ a, (A a).tests = (r • ·) '' (A' a).tests) :
    (slackInterpretation q s o atom A).IsRescaling (slackInterpretation q' s o atom A')
      (smulUnit h0 htop) where
  isScalar := isScalar_smul_one r
  isScalar_neg := isScalar_smul_one r⁻¹
  leafPoints_eq l := by
    show (A (atom l)).leaf l (s l) = _ +ᵥ (A' (atom l)).leaf l (s l)
    cases h : s l with
    | pos =>
      simp only [UniformPoints.scaleExponent, h, zero_zsmul, zero_vadd]
      simp only [AtomType.leaf, AtomType.side, hp]
    | neg =>
      simp only [UniformPoints.scaleExponent, h, one_zsmul]
      simp only [AtomType.leaf, AtomType.side, ht]
      exact image_relabel_smul h0 htop l _
  leafTests_eq l := by
    show (A (atom l)).leaf l (s l).flip = _ +ᵥ (A' (atom l)).leaf l (s l).flip
    cases h : s l with
    | pos =>
      simp only [UniformPoints.scaleExponent, h, sub_zero, one_zsmul, Sign.flip]
      simp only [AtomType.leaf, AtomType.side, ht]
      exact image_relabel_smul h0 htop l _
    | neg =>
      simp only [UniformPoints.scaleExponent, h, sub_self, zero_zsmul, zero_vadd, Sign.flip]
      simp only [AtomType.leaf, AtomType.side, hp]

/-! ## The rescaling -/

/-- **The rescaling** (Paper III at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (3)
at `=λ[ ]`: "So the uniform points at `=λ[ ]` are `λ^{1 - χ}` times those at `=[ ]`"), at every
focus `q`: for `0 < λ < ∞`, a series is a uniform point of a sequent `G, Γ` with distinct leaves
at `q` exactly when `λ^{-c}` times it is a uniform point at the focus that accepts `Z` when `q`
accepts `λ Z`, `c` the exponent of the par of the sequent. The interpretations correspond by the
paper's map, the tests divided by `λ`, and its inverse. This relates the uniform points at two
foci; it does not by itself describe them by mix nets. -/
theorem mem_slackUniformPoints_iff_smul {q : CfgSeries Sym → Prop} (h0 : r ≠ 0) (htop : r ≠ ⊤)
    {G : Formula Sym} {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ))
    {f : CfgSeries Sym} :
    Additive.ofMul f ∈ slackUniformPoints (slackInterpretations q s o atom) (G :: Γ) ↔
      Additive.ofMul (r ^ (-scaleExponent s (Sequent.par G Γ)) • f) ∈
        slackUniformPoints (slackInterpretations (fun Z => q (r • Z)) s o atom) (G :: Γ) := by
  rw [UniformPoints.slackUniformPoints_eq_vadd (v := smulUnit h0 htop)
    (I' := slackInterpretations (fun Z => q (r • Z)) s o atom) ?_ ?_ hd,
    Set.mem_vadd_set_iff_neg_vadd_mem, ← neg_zsmul, zsmul_smulUnit_vadd]
  · rintro _ ⟨A, rfl⟩
    refine ⟨_, ⟨fun a => (A a).smulTests r⁻¹ fun Z hZ => ?_, rfl⟩,
      isRescaling_slackInterpretation h0 htop (fun a => rfl) fun a => ?_⟩
    · show q (r • r⁻¹ • Z)
      rwa [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
    · show (A a).tests = (r • ·) '' ((r⁻¹ • ·) '' (A a).tests)
      rw [Set.image_image]
      simp only [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul, Set.image_id']
  · rintro _ ⟨A', rfl⟩
    exact ⟨_, ⟨fun a => (A' a).smulTests r fun Z hZ => hZ, rfl⟩,
      isRescaling_slackInterpretation h0 htop (fun a => rfl) fun a => rfl⟩

/-- **The rescaling at `=λ[ ]`** (Paper III at main 53df42cb, the proof of Theorem 8.29 (LOG-468),
item (3) at `=λ[ ]`: "So the uniform points at `=λ[ ]` are `λ^{1 - χ}` times those at `=[ ]`"):
for `0 < λ < ∞`, a series is a uniform point of a sequent `G, Γ` with distinct leaves at `=λ[ ]`
exactly when `λ^{-c}` times it is a uniform point at `=[ ]`, `c` the exponent of the par of the
sequent. -/
theorem mem_slackUniformPoints_eq_smul_one_iff_smul (h0 : r ≠ 0) (htop : r ≠ ⊤)
    {G : Formula Sym} {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ))
    {f : CfgSeries Sym} :
    Additive.ofMul f ∈ slackUniformPoints (slackInterpretations (· = r • 1) s o atom) (G :: Γ) ↔
      Additive.ofMul (r ^ (-scaleExponent s (Sequent.par G Γ)) • f) ∈
        slackUniformPoints (slackInterpretations (· = 1) s o atom) (G :: Γ) := by
  have hq : (fun Z : CfgSeries Sym => r • Z = r • 1) = (· = 1) := by
    funext Z
    refine propext ⟨fun hZ => ?_, fun hZ => by rw [hZ]⟩
    have := congrArg (r⁻¹ • ·) hZ
    simpa only [smul_smul, ENNReal.inv_mul_cancel h0 htop, one_smul] using this
  have key : ∀ (q₁ q₂ : CfgSeries Sym → Prop) (z : Additive (CfgSeries Sym)), q₁ = q₂ →
      (z ∈ slackUniformPoints (slackInterpretations q₁ s o atom) (G :: Γ) ↔
        z ∈ slackUniformPoints (slackInterpretations q₂ s o atom) (G :: Γ)) := by
    rintro _ _ _ rfl
    rfl
  rw [mem_slackUniformPoints_iff_smul h0 htop hd]
  exact key _ _ _ hq

end CfgSeries

/-! ## The converse of Theorem 8.29(3) at `=λ[ ]` -/

namespace CfgMixNets

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type w} {q : CfgSeries Sym → Prop}
  {s : Sym → Sign} {o : Sym} {atom : Sym → Atom} {r : ℝ≥0∞}

/-- **The converse of Theorem 8.29(3) by the rescaling**, one inclusion (Paper III at main
53df42cb, the proof of Theorem 8.29 (LOG-468), item (3) at `=λ[ ]`), at every focus that accepts
`λ[ ]`, `0 < λ < ∞`, and accepts no outcome of weight `∞` at `[ ]`: a uniform point of `G, Γ`
with distinct leaves is `λ^{1 - χ} e^π`, written `(λ⁻¹)^{|π| - t - 1} e^π`, for a mix net `π` of
the par of the sequent, `t` its number of tensors. The rescaling takes the point to the focus
that accepts `Z` when the first accepts `λ Z`, where step (S5) applies; `c = 1 - χ` as `π` has
one pair per positive leaf, and `χ ≥ 1` by the count of mix rules. -/
theorem exists_isMixNet_of_uniform_smul (h0 : r ≠ 0) (htop : r ≠ ⊤) (hq : q (r • 1))
    (hq' : ∀ Z : CfgSeries Sym, q Z → Z 1 ≠ ⊤) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ)) :
    ∃ L : Finset (Sym × Sym), IsMixNet atom s (Sequent.par G Γ) L ∧
      f = (r⁻¹) ^ (L.card - (Sequent.par G Γ).tensors - 1) • ∏ p ∈ L, CfgSeries.wire p.1 p.2 := by
  rw [CfgSeries.mem_slackUniformPoints_iff_smul h0 htop hd] at hf
  obtain ⟨L, hL, hfL⟩ := exists_isMixNet_of_uniform (q := fun Z => q (r • Z)) hq
    (fun Z hZ hZtop => hq' _ hZ (by rw [CfgSeries.smul_apply, hZtop, ENNReal.mul_top h0])) hd hf
  refine ⟨L, hL, ?_⟩
  have hc := UniformPoints.scaleExponent_eq_of_isLinking hL.1 hL.2.1
  have ht := hL.tensors_lt_card
  have hf' : f = r ^ scaleExponent s (Sequent.par G Γ) • ∏ p ∈ L, CfgSeries.wire p.1 p.2 := by
    rw [← hfL, smul_smul, ← ENNReal.zpow_add h0 htop, add_neg_cancel, zpow_zero, one_smul]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, L.card = (Sequent.par G Γ).tensors + 1 + k :=
    ⟨L.card - (Sequent.par G Γ).tensors - 1, by omega⟩
  have hck : scaleExponent s (Sequent.par G Γ) = -(k : ℤ) := by rw [hc, hk]; push_cast; ring
  have hk' : L.card - (Sequent.par G Γ).tensors - 1 = k := by omega
  rw [hf', hck, hk', ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]

/-- **The converse of Theorem 8.29(3) at `=λ[ ]`**, one inclusion: for `0 < λ < ∞`, a uniform
point of `G, Γ` with distinct leaves at the focus `=λ[ ]` is `(λ⁻¹)^{|π| - t - 1} e^π` for a mix
net `π` of the par of the sequent, as `=λ[ ]` accepts `λ[ ]` and only that outcome, of weight `λ`
at `[ ]`. -/
theorem exists_isMixNet_of_uniform_eq_smul_one (h0 : r ≠ 0) (htop : r ≠ ⊤) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations (· = r • 1) s o atom) (G :: Γ)) :
    ∃ L : Finset (Sym × Sym), IsMixNet atom s (Sequent.par G Γ) L ∧
      f = (r⁻¹) ^ (L.card - (Sequent.par G Γ).tensors - 1) • ∏ p ∈ L, CfgSeries.wire p.1 p.2 :=
  exists_isMixNet_of_uniform_smul (q := (· = r • 1)) h0 htop rfl
    (fun Z hZ => by rw [hZ, CfgSeries.smul_apply, CfgSeries.one_apply_one, mul_one]; exact htop)
    hd hf

/-- **Theorem 8.29(3) at `=λ[ ]`, both inclusions** (Paper III at main 53df42cb, Theorem 8.29
(LOG-468), item (3): "At the focus `=λ[ ]`, `0 < λ < ∞`, the uniform points of a sequent are
exactly the series `λ^{1 - χ} e^π`, for `π` a mix net"), for sequents `G, Γ` with distinct leaves,
in one set of symbols: the uniform points at `=λ[ ]` are exactly the series
`(λ⁻¹)^{|π| - t - 1} e^π` for the mix nets `π` of the par of the sequent. The inclusion from nets
is `CfgSeries.smul_prod_wire_mem_slackUniformPoints`. -/
theorem mem_slackUniformPoints_eq_smul_one_iff (h0 : r ≠ 0) (htop : r ≠ ⊤) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym} :
    Additive.ofMul f ∈
        slackUniformPoints (CfgSeries.slackInterpretations (· = r • 1) s o atom) (G :: Γ) ↔
      ∃ L : Finset (Sym × Sym), IsMixNet atom s (Sequent.par G Γ) L ∧
        f = (r⁻¹) ^ (L.card - (Sequent.par G Γ).tensors - 1) • ∏ p ∈ L, CfgSeries.wire p.1 p.2 := by
  refine ⟨exists_isMixNet_of_uniform_eq_smul_one h0 htop hd, ?_⟩
  rintro ⟨L, hL, rfl⟩ T hT
  have hT' := CfgSeries.smul_prod_wire_mem_slackUniformPoints h0 htop hL T hT
  rwa [T.seqPoints_singleton, ← T.seqPoints_eq_points_par hd] at hT'

end CfgMixNets

end Contraction.AtOne
