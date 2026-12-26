import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.LiteralFree
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.SlackInterpretations

/-!
# Uniform points that are no multiple of the series of a net, at the focus `=0`

Paper III (Logic) at main 556a49f3, Theorem 8.29 (LOG-468), item (4), for unit-free
multiplicative linear logic read in one set of symbols `Sym`, in the model of the series under the
product (`ProductModel.lean`), for the interpretations of Definition 8.17 (LOG-457) of
`SlackInterpretations.lean` with one atom: "At the focus `=0` and at the empty focus, the uniform
points of `⊢ α*, α, α* ⊗ α*, α ⊗ α` include series that are no multiple of the series of a proof
net."

* **Adding a scalar** (`CfgSeries.add_smul_one_mem_seqPoints`): if `z` is a point of a nonempty
  sequent, and at each formula every test of the other formulas has the expectation `0` on their
  leaves, then `z + c[ ]` is a point, for every `c`. The sum is that of series, not the sum of the
  model, which is the product.
* **The sequent** (`CfgSeries.witnessSequent`, on the leaves `l₁, …, l₆` with the signs
  `-, +, -, -, +, +`) and a proof net of it (`CfgSeries.witnessNet`, the linking
  `{l₅–l₁, l₂–l₃, l₆–l₄}`, `CfgSeries.proofLinking_witnessNet`).
* **The tests at each output** (`CfgSeries.literalFree_eq_zero_of_mem_seqTests`), at a focus that
  accepts no scalar but `0`: for each formula of the sequent, every test of the other formulas has
  no part without literals, and so the expectation `0` on their leaves, as that expectation is the
  part without literals (`CfgSeries.expect_eq_literalFree_of_liesOn`; Paper III: "`c = 0` at every
  output"). A point `u` and a test `x` of the type of the atom meet in `0`, so `u₀ · x₀ = 0`.
  At the output `α`, either the test `u` at the leaf `l₁` has `u₀ = 0`, or the test `t₅₆` of
  `α ⊗ α` carries `u`, read at `l₅`, to a test of `α` without part without literals, so that
  `(t₅₆)₀₀ = 0` (`CfgSeries.literalFree_eq_zero_of_mem_tests_tensor`). The output `α*` is dual,
  and at the outputs `α* ⊗ α*` and `α ⊗ α` the tests at `l₁` and `l₂` give the factor
  `u₀ · x₀ = 0`.
* **Uniform points** (`CfgSeries.add_smul_one_mem_slackUniformPoints`): so for every proof `π` of
  the sequent and every `c`, `e^π + c[ ]` is a uniform point, as `e^π` is
  (`CfgSeries.prod_wire_mem_seqPoints`).
* **No multiple** (`CfgSeries.prod_wire_add_one_ne_smul`): `e^π + [ ]` is no multiple of the
  series of any linking, by its weights at `[ ]` and at a wire.
* **Theorem 8.29(4)** (`CfgSeries.exists_mem_slackUniformPoints_ne_smul`, and for the two foci
  `CfgSeries.exists_mem_slackUniformPoints_ne_smul_of_eq_zero` and
  `CfgSeries.exists_mem_slackUniformPoints_ne_smul_of_empty`): at every focus that accepts no
  scalar but `0`, the focus `=0` and the empty focus among them, the sequent has a uniform point
  that is no multiple of the series of any linking. Paper III's proof treats the empty focus
  apart ("every series is uniform"); here the argument at `=0` covers it, as the empty focus
  accepts nothing.

Package declarations used: `CfgSeries.literalFree`, `CfgSeries.literalFree_mul`,
`CfgSeries.literalFree_relabel_equiv`, `CfgSeries.expect_eq_literalFree`,
`CfgSeries.literalFree_mul_literalFree_eq_zero`, `CfgSeries.exp_sum_wire_add_one_ne_smul` (from
`Lists/AtOne/Cfg/LiteralFree.lean`); `CfgSeries.slackInterpretation`,
`CfgSeries.slackInterpretations`, `CfgSeries.AtomType`, `CfgSeries.AtomType.side`,
`CfgSeries.AtomType.leaf`, `CfgSeries.AtomType.meet_side`, `CfgSeries.prod_wire_mem_seqPoints`,
`CfgSeries.prod_wire_eq_exp` (from `SlackInterpretations.lean`); `CfgSeries.HasLiteral`,
`CfgSeries.execute_eq`, `CfgSeries.wire` (from `ProductModel.lean`);
`UniformPoints.SlackInterpretation.seqPoints`, `UniformPoints.SlackInterpretation.seqTests`,
`UniformPoints.SlackInterpretation.seqTests_perm`,
`UniformPoints.SlackInterpretation.liesOn_of_mem_tests`,
`UniformPoints.SlackInterpretation.liesOn_of_mem_seqTests`, `UniformPoints.slackUniformPoints`,
`UniformPoints.LiesOn` (from `UniformPoints/`); `ProofLinking`, `Sequent.DistinctLeaves`,
`Sequent.leaves` (from `ProofNets/`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open UniformPoints (SlackInterpretation slackUniformPoints)
open scoped ENNReal Pointwise

universe u

namespace CfgSeries

variable {Sym : Type u}

/-! ## Adding a scalar to a point -/

/-- In the model, a series that lies on `R` with one sign at each symbol executes on `R` to its
part without literals. -/
theorem expect_eq_literalFree_of_liesOn {x : Additive (CfgSeries Sym)} {t : Sym → Sign}
    {R : Set Sym} (h : UniformPoints.LiesOn x t R) :
    expect R (Additive.toMul x) = literalFree (Additive.toMul x) :=
  expect_eq_literalFree fun E hE p hp =>
    h p.2 p.1 (show HasLiteral (Additive.toMul x) p.2 p.1 from ⟨E, hE, hp⟩)

/-- **Adding a scalar to a point of a sequent**: if `z` is a point of a nonempty sequent `Γ` in an
interpretation `T` in the model of the series under the product, and, for each formula of `Γ`,
every test of the other formulas has the expectation `0` on their leaves, then `z + c[ ]` is a
point of `Γ`, for every `c`; the sum is the sum of series. -/
theorem add_smul_one_mem_seqPoints [DecidableEq Sym] {q : Additive (CfgSeries Sym) → Prop}
    {s : Sym → Sign} (T : SlackInterpretation q s) {Γ : List (Formula Sym)} (hΓ : Γ ≠ [])
    {z : CfgSeries Sym} (hz : Additive.ofMul z ∈ T.seqPoints Γ)
    (h : ∀ F Δ, Γ.Perm (F :: Δ) → ∀ x ∈ T.seqTests Δ,
      expect ↑(Sequent.leaves Δ) (Additive.toMul x) = 0)
    (c : ℝ≥0∞) : Additive.ofMul (z + c • 1) ∈ T.seqPoints Γ := by
  refine T.mem_seqPoints.2 ⟨fun a s' ha => ?_, fun hnil => absurd hnil hΓ, fun F Δ hp x hx => ?_⟩
  · obtain ⟨E, hE, hpE⟩ : HasLiteral (z + c • 1) a s' := ha
    by_cases hzE : z E = 0
    · have hE1 : E = 1 := by
        by_contra hne
        exact hE (by rw [add_apply, hzE, smul_apply, one_apply_of_ne hne, mul_zero, add_zero])
      rw [hE1, Configuration.heads_one] at hpE
      exact absurd hpE (Set.notMem_empty _)
    · exact hz.1 a s' (show HasLiteral z a s' from ⟨E, hzE, hpE⟩)
  · have hxz := hz.2.2 F Δ hp x hx
    have key : expect ↑(Sequent.leaves Δ) (Additive.toMul x * (z + c • 1)) =
        expect ↑(Sequent.leaves Δ) (Additive.toMul x * z) := by
      rw [mul_add, mul_smul', mul_one, expect_add, expect_smul, h F Δ hp x hx, smul_zero,
        add_zero]
    rw [execute_eq, toMul_add, toMul_ofMul, key]
    rw [execute_eq, toMul_add, toMul_ofMul] at hxz
    exact hxz

/-! ## The sequent `⊢ α*, α, α* ⊗ α*, α ⊗ α` -/

/-- **The sequent of Theorem 8.29(4)** (Paper III at main 556a49f3, Theorem 8.29 (LOG-468), item
(4)), `⊢ α*, α, α* ⊗ α*, α ⊗ α`, on the leaves `l₁, …, l₆` in order; the signs of the leaves,
`-, +, -, -, +, +`, are those of the interpretation. -/
def witnessSequent (l₁ l₂ l₃ l₄ l₅ l₆ : Sym) : List (Formula Sym) :=
  [.leaf l₁, .leaf l₂, .tensor (.leaf l₃) (.leaf l₄), .tensor (.leaf l₅) (.leaf l₆)]

variable [DecidableEq Sym]

/-- **A proof net of the sequent**: the linking `{l₅–l₁, l₂–l₃, l₆–l₄}`, each pair a positive leaf
and a negative one. -/
def witnessNet (l₁ l₂ l₃ l₄ l₅ l₆ : Sym) : Finset (Sym × Sym) :=
  {(l₅, l₁), (l₂, l₃), (l₆, l₄)}

variable {s : Sym → Sign} {l₁ l₂ l₃ l₄ l₅ l₆ : Sym}

/-- The linking `{l₅–l₁, l₂–l₃, l₆–l₄}` is the linking of a proof of `⊢ α*, α, α* ⊗ α*, α ⊗ α`:
the axioms `⊢ α₃*, α₂` and `⊢ α₄*, α₆` give `⊢ α₃* ⊗ α₄*, α₂, α₆`, and with the axiom
`⊢ α₅, α₁*` the tensor rule gives `⊢ α₅ ⊗ α₆, α₁*, α₃* ⊗ α₄*, α₂`. -/
theorem proofLinking_witnessNet (h₁ : s l₁ = .neg) (h₂ : s l₂ = .pos) (h₃ : s l₃ = .neg)
    (h₄ : s l₄ = .neg) (h₅ : s l₅ = .pos) (h₆ : s l₆ = .pos) :
    ProofLinking (fun _ : Sym => ()) s false (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆)
      (witnessNet l₁ l₂ l₃ l₄ l₅ l₆) := by
  have h₁₅ : ProofLinking (fun _ : Sym => ()) s false [.leaf l₅, .leaf l₁] {(l₅, l₁)} :=
    .exchange (List.Perm.swap _ _ []) (.axiomRule h₅ h₁ rfl)
  have h₃₄ : ProofLinking (fun _ : Sym => ()) s false
      [.leaf l₆, .tensor (.leaf l₃) (.leaf l₄), .leaf l₂] ({(l₂, l₃)} ∪ {(l₆, l₄)}) :=
    .exchange (List.perm_append_singleton (Formula.leaf l₆)
      [Formula.tensor (Formula.leaf l₃) (Formula.leaf l₄), Formula.leaf l₂])
      (ProofLinking.tensor (Γ := [.leaf l₂]) (Δ := [.leaf l₆]) (.axiomRule h₂ h₃ rfl)
        (.axiomRule h₆ h₄ rfl))
  have h₅₆ : ProofLinking (fun _ : Sym => ()) s false
      [.tensor (.leaf l₅) (.leaf l₆), .leaf l₁, .tensor (.leaf l₃) (.leaf l₄), .leaf l₂]
      ({(l₅, l₁)} ∪ ({(l₂, l₃)} ∪ {(l₆, l₄)})) :=
    .tensor h₁₅ h₃₄
  have hnet : witnessNet l₁ l₂ l₃ l₄ l₅ l₆ = {(l₅, l₁)} ∪ ({(l₂, l₃)} ∪ {(l₆, l₄)}) := by
    rw [witnessNet, Finset.insert_eq, Finset.insert_eq]
  rw [hnet]
  refine .exchange ?_ h₅₆
  unfold witnessSequent
  exact (List.perm_append_singleton (Formula.tensor (Formula.leaf l₅) (Formula.leaf l₆))
    [Formula.leaf l₁, Formula.tensor (Formula.leaf l₃) (Formula.leaf l₄),
      Formula.leaf l₂]).symm.trans (.cons _ (.swap _ _ _))

/-! ## The tests at each output, at a focus that accepts no scalar but `0` -/

variable {q : CfgSeries Sym → Prop} {o : Sym}

/-- A test of a leaf `l` of the sign `t`, in an interpretation of Definition 8.17 with one atom:
a series of the sign `t*` of the type of the atom, renamed `o ↦ l`, with the same part without
literals. -/
theorem exists_of_mem_tests_leaf (A : Unit → AtomType q o) {l : Sym} {t : Sign} (hl : s l = t)
    {x : Additive (CfgSeries Sym)}
    (hx : x ∈ (slackInterpretation q s o (fun _ => ()) A).tests (.leaf l)) :
    ∃ σ ∈ (A ()).side t.flip, literalFree (Additive.toMul x) = literalFree σ := by
  have hx' : x ∈ (A ()).leaf l (s l).flip := hx
  rw [hl] at hx'
  obtain ⟨σ, hσ, rfl⟩ := hx'
  exact ⟨σ, hσ, literalFree_relabel_equiv _ σ⟩

/-- A series of the sign `t` of the type of the atom, renamed `o ↦ l`, is a point of a leaf `l` of
the sign `t`. -/
theorem relabel_mem_points_leaf (A : Unit → AtomType q o) {l : Sym} {t : Sign} (hl : s l = t)
    {σ : CfgSeries Sym} (hσ : σ ∈ (A ()).side t) :
    Additive.ofMul (relabel (Equiv.swap o l) σ) ∈
      (slackInterpretation q s o (fun _ => ()) A).points (.leaf l) := by
  show _ ∈ (A ()).leaf l (s l)
  rw [hl]
  exact ⟨σ, hσ, rfl⟩

/-- **The tests of a tensor of two leaves of one sign `t`** (Paper III at main 556a49f3, the proof
of Theorem 8.29 (LOG-468), item (4), at the output `α`: "if `u₀ ≠ 0`, then `t₅₆ ∘₅ u` is a test of
`α` whose part without literals contains `(t₅₆)₀₀ · u₀`, so `(t₅₆)₀₀ = 0`"), at a focus that
accepts no scalar but `0`: if `σ` is a series of the sign `t` of the type of the atom with a part
without literals, then every test `z` of `a ⊗ b` has none. Read at `a`, as `σ'`, `σ` is a point
of `a`, so `z` carries it to a test of `b`, a series `x` of the sign `t*` of the type, renamed;
`σ` and `x` meet in `0`, so `x₀ = 0`, and `E_{a,b}[σ' · z]`, the vacuum of that test, is `x₀ = 0`;
so `σ₀ · z₀ = σ'₀ · z₀ = 0`. -/
theorem literalFree_eq_zero_of_mem_tests_tensor (hq : ∀ σ, q σ → σ = 0)
    (A : Unit → AtomType q o) {a b : Sym} {t : Sign} (ha : s a = t) (hb : s b = t)
    {σ : CfgSeries Sym} (hσ : σ ∈ (A ()).side t) (hσ0 : literalFree σ ≠ 0)
    {z : Additive (CfgSeries Sym)}
    (hz : z ∈ (slackInterpretation q s o (fun _ => ()) A).tests (.tensor (.leaf a) (.leaf b))) :
    literalFree (Additive.toMul z) = 0 := by
  have hy := hz.2.1 _ (relabel_mem_points_leaf A ha hσ)
  obtain ⟨x, hx, hxy⟩ := exists_of_mem_tests_leaf A hb hy
  have hx0 : literalFree x = 0 :=
    (mul_eq_zero.1 (literalFree_mul_literalFree_eq_zero
      (hq _ ((A ()).meet_side hσ hx)))).resolve_left hσ0
  have hb0 := expect_eq_literalFree_of_liesOn
    ((slackInterpretation q s o (fun _ => ()) A).liesOn_of_mem_tests hy)
  rw [hxy, hx0, execute_eq, toMul_ofMul, expect_expect, toMul_add,
    toMul_ofMul] at hb0
  have h0 := literalFree_mul_literalFree_eq_zero hb0
  rw [literalFree_relabel_equiv] at h0
  exact (mul_eq_zero.1 h0).resolve_left hσ0

/-- **The tests at each output** (Paper III at main 556a49f3, the proof of Theorem 8.29 (LOG-468),
item (4): "`c = 0` at every output"), at a focus that accepts no scalar but `0`: for each formula
`F` of `⊢ α*, α, α* ⊗ α*, α ⊗ α`, every test of the other formulas has no part without literals.
At the output `α*`, the test at `l₂` has none, or the test of `α* ⊗ α*` has none; at the output
`α`, the test at `l₁` has none, or the test of `α ⊗ α` has none; at the outputs `α* ⊗ α*` and
`α ⊗ α`, the tests at `l₁` and `l₂` meet in `0`. -/
theorem literalFree_eq_zero_of_mem_seqTests (hq : ∀ σ, q σ → σ = 0) (A : Unit → AtomType q o)
    (h₁ : s l₁ = .neg) (h₂ : s l₂ = .pos) (h₃ : s l₃ = .neg) (h₄ : s l₄ = .neg)
    (h₅ : s l₅ = .pos) (h₆ : s l₆ = .pos) {F : Formula Sym} {Δ : List (Formula Sym)}
    (hΔ : (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆).Perm (F :: Δ)) {x : Additive (CfgSeries Sym)}
    (hx : x ∈ (slackInterpretation q s o (fun _ => ()) A).seqTests Δ) :
    literalFree (Additive.toMul x) = 0 := by
  have hmeet : ∀ {σ₁ σ₂ : CfgSeries Sym}, σ₁ ∈ (A ()).side .pos → σ₂ ∈ (A ()).side .neg →
      literalFree σ₁ * literalFree σ₂ = 0 := fun h h' =>
    literalFree_mul_literalFree_eq_zero (hq _ ((A ()).meet_side h h'))
  have hF : F ∈ witnessSequent l₁ l₂ l₃ l₄ l₅ l₆ := hΔ.symm.subset List.mem_cons_self
  simp only [witnessSequent, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · -- the output `α*`, at `l₁`
    have hperm : Δ.Perm
        [.leaf l₂, .tensor (.leaf l₃) (.leaf l₄), .tensor (.leaf l₅) (.leaf l₆)] :=
      List.Perm.cons_inv hΔ.symm
    rw [(slackInterpretation q s o (fun _ => ()) A).seqTests_perm hperm] at hx
    obtain ⟨t₂, ht₂, _, ⟨t₃₄, ht₃₄, _, ⟨t₅₆, -, w, -, rfl⟩, rfl⟩, rfl⟩ := hx
    obtain ⟨σ₂, hσ₂, hl₂⟩ := exists_of_mem_tests_leaf A h₂ ht₂
    rw [toMul_add, literalFree_mul, hl₂]
    by_cases h0 : literalFree σ₂ = 0
    · rw [h0, zero_mul]
    · rw [toMul_add, literalFree_mul,
        literalFree_eq_zero_of_mem_tests_tensor hq A h₃ h₄ hσ₂ h0 ht₃₄, zero_mul, mul_zero]
  · -- the output `α`, at `l₂`
    have hperm : Δ.Perm
        [.leaf l₁, .tensor (.leaf l₃) (.leaf l₄), .tensor (.leaf l₅) (.leaf l₆)] :=
      List.Perm.cons_inv (hΔ.symm.trans (List.Perm.swap _ _ _))
    rw [(slackInterpretation q s o (fun _ => ()) A).seqTests_perm hperm] at hx
    obtain ⟨t₁, ht₁, _, ⟨t₃₄, -, _, ⟨t₅₆, ht₅₆, w, -, rfl⟩, rfl⟩, rfl⟩ := hx
    obtain ⟨σ₁, hσ₁, hl₁⟩ := exists_of_mem_tests_leaf A h₁ ht₁
    rw [toMul_add, literalFree_mul, hl₁]
    by_cases h0 : literalFree σ₁ = 0
    · rw [h0, zero_mul]
    · rw [toMul_add, literalFree_mul, toMul_add, literalFree_mul,
        literalFree_eq_zero_of_mem_tests_tensor hq A h₅ h₆ hσ₁ h0 ht₅₆, zero_mul, mul_zero,
        mul_zero]
  · -- the output `α* ⊗ α*`
    have hperm : Δ.Perm [.leaf l₁, .leaf l₂, .tensor (.leaf l₅) (.leaf l₆)] :=
      List.Perm.cons_inv (hΔ.symm.trans (List.perm_middle
        (l₁ := [Formula.leaf l₁, Formula.leaf l₂])
        (a := Formula.tensor (Formula.leaf l₃) (Formula.leaf l₄))
        (l₂ := [Formula.tensor (Formula.leaf l₅) (Formula.leaf l₆)])))
    rw [(slackInterpretation q s o (fun _ => ()) A).seqTests_perm hperm] at hx
    obtain ⟨t₁, ht₁, _, ⟨t₂, ht₂, _, ⟨t₅₆, -, w, -, rfl⟩, rfl⟩, rfl⟩ := hx
    obtain ⟨σ₁, hσ₁, hl₁⟩ := exists_of_mem_tests_leaf A h₁ ht₁
    obtain ⟨σ₂, hσ₂, hl₂⟩ := exists_of_mem_tests_leaf A h₂ ht₂
    rw [toMul_add, literalFree_mul, toMul_add, literalFree_mul, hl₁, hl₂,
      ← mul_assoc, hmeet hσ₁ hσ₂, zero_mul]
  · -- the output `α ⊗ α`
    have hperm : Δ.Perm [.leaf l₁, .leaf l₂, .tensor (.leaf l₃) (.leaf l₄)] :=
      List.Perm.cons_inv (hΔ.symm.trans
        (List.perm_append_singleton (Formula.tensor (Formula.leaf l₅) (Formula.leaf l₆))
          [Formula.leaf l₁, Formula.leaf l₂, Formula.tensor (Formula.leaf l₃) (Formula.leaf l₄)]))
    rw [(slackInterpretation q s o (fun _ => ()) A).seqTests_perm hperm] at hx
    obtain ⟨t₁, ht₁, _, ⟨t₂, ht₂, _, ⟨t₃₄, -, w, -, rfl⟩, rfl⟩, rfl⟩ := hx
    obtain ⟨σ₁, hσ₁, hl₁⟩ := exists_of_mem_tests_leaf A h₁ ht₁
    obtain ⟨σ₂, hσ₂, hl₂⟩ := exists_of_mem_tests_leaf A h₂ ht₂
    rw [toMul_add, literalFree_mul, toMul_add, literalFree_mul, hl₁, hl₂,
      ← mul_assoc, hmeet hσ₁ hσ₂, zero_mul]

/-! ## Theorem 8.29(4) -/

/-- **`e^π + c[ ]` is a uniform point of `⊢ α*, α, α* ⊗ α*, α ⊗ α`** (Paper III at main 556a49f3,
the proof of Theorem 8.29 (LOG-468), item (4): "So `e^π + σ` is uniform"), at every focus that
accepts no scalar but `0`, for the interpretations of Definition 8.17 with one atom: for every
proof of the sequent with the linking `π`, and every `c`. -/
theorem add_smul_one_mem_slackUniformPoints (hq : ∀ σ, q σ → σ = 0)
    (hd : Sequent.DistinctLeaves (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆)) (h₁ : s l₁ = .neg)
    (h₂ : s l₂ = .pos) (h₃ : s l₃ = .neg) (h₄ : s l₄ = .neg) (h₅ : s l₅ = .pos)
    (h₆ : s l₆ = .pos) {L : Finset (Sym × Sym)}
    (hL : ProofLinking (fun _ : Sym => ()) s false (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆) L)
    (c : ℝ≥0∞) :
    Additive.ofMul (∏ p ∈ L, wire p.1 p.2 + c • 1) ∈
      slackUniformPoints (slackInterpretations q s o fun _ => ())
        (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆) := by
  rintro _ ⟨A, rfl⟩
  refine add_smul_one_mem_seqPoints _ (List.cons_ne_nil _ _) (prod_wire_mem_seqPoints A hL hd)
    (fun F Δ hΔ x hx => ?_) c
  rw [expect_eq_literalFree_of_liesOn
    ((slackInterpretation q s o (fun _ => ()) A).liesOn_of_mem_seqTests hx)]
  exact literalFree_eq_zero_of_mem_seqTests hq A h₁ h₂ h₃ h₄ h₅ h₆ hΔ hx

omit [DecidableEq Sym] in
/-- **`e^π + [ ]` is no multiple of the series of a linking** (Paper III at main 556a49f3, the
proof of Theorem 8.29 (LOG-468), item (4): "for `σ = [ ]` it is no multiple of `e^π`, by its
weights at `[ ]` and at a wire"), for a linking `π` with a pair, and every linking `π'`. -/
theorem prod_wire_add_one_ne_smul {L : Finset (Sym × Sym)} {p₀ : Sym × Sym} (hp₀ : p₀ ∈ L)
    (L' : Finset (Sym × Sym)) (c : ℝ≥0∞) :
    ∏ p ∈ L, wire p.1 p.2 + 1 ≠ c • ∏ p ∈ L', wire p.1 p.2 := by
  rw [prod_wire_eq_exp, prod_wire_eq_exp]
  exact exp_sum_wire_add_one_ne_smul hp₀ L' c

/-- **Theorem 8.29(4)** (Paper III at main 556a49f3, Theorem 8.29 (LOG-468), item (4)), read in
one set of symbols, for the interpretations of Definition 8.17 with one atom: at every focus that
accepts no scalar but `0`, the uniform points of `⊢ α*, α, α* ⊗ α*, α ⊗ α` include a series that
is no multiple of the series of any linking, a fortiori of any proof net: `e^π + [ ]`, for the
proof net `π = {l₅–l₁, l₂–l₃, l₆–l₄}`. -/
theorem exists_mem_slackUniformPoints_ne_smul (hq : ∀ σ, q σ → σ = 0)
    (hd : Sequent.DistinctLeaves (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆)) (h₁ : s l₁ = .neg)
    (h₂ : s l₂ = .pos) (h₃ : s l₃ = .neg) (h₄ : s l₄ = .neg) (h₅ : s l₅ = .pos)
    (h₆ : s l₆ = .pos) :
    ∃ z ∈ slackUniformPoints (slackInterpretations q s o fun _ => ())
        (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆),
      ∀ (L : Finset (Sym × Sym)) (c : ℝ≥0∞), Additive.toMul z ≠ c • ∏ p ∈ L, wire p.1 p.2 := by
  have hz := add_smul_one_mem_slackUniformPoints (o := o) hq hd h₁ h₂ h₃ h₄ h₅ h₆
    (proofLinking_witnessNet h₁ h₂ h₃ h₄ h₅ h₆) 1
  rw [one_smul] at hz
  exact ⟨_, hz, fun L c => prod_wire_add_one_ne_smul (Finset.mem_insert_self _ _) L c⟩

/-- **Theorem 8.29(4) at the focus `=0`**. -/
theorem exists_mem_slackUniformPoints_ne_smul_of_eq_zero
    (hd : Sequent.DistinctLeaves (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆)) (h₁ : s l₁ = .neg)
    (h₂ : s l₂ = .pos) (h₃ : s l₃ = .neg) (h₄ : s l₄ = .neg) (h₅ : s l₅ = .pos)
    (h₆ : s l₆ = .pos) :
    ∃ z ∈ slackUniformPoints (slackInterpretations (· = 0) s o fun _ => ())
        (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆),
      ∀ (L : Finset (Sym × Sym)) (c : ℝ≥0∞), Additive.toMul z ≠ c • ∏ p ∈ L, wire p.1 p.2 :=
  exists_mem_slackUniformPoints_ne_smul (fun _ h => h) hd h₁ h₂ h₃ h₄ h₅ h₆

/-- **Theorem 8.29(4) at the empty focus**. -/
theorem exists_mem_slackUniformPoints_ne_smul_of_empty
    (hd : Sequent.DistinctLeaves (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆)) (h₁ : s l₁ = .neg)
    (h₂ : s l₂ = .pos) (h₃ : s l₃ = .neg) (h₄ : s l₄ = .neg) (h₅ : s l₅ = .pos)
    (h₆ : s l₆ = .pos) :
    ∃ z ∈ slackUniformPoints (slackInterpretations (fun _ => False) s o fun _ => ())
        (witnessSequent l₁ l₂ l₃ l₄ l₅ l₆),
      ∀ (L : Finset (Sym × Sym)) (c : ℝ≥0∞), Additive.toMul z ≠ c • ∏ p ∈ L, wire p.1 p.2 :=
  exists_mem_slackUniformPoints_ne_smul (fun _ h => h.elim) hd h₁ h₂ h₃ h₄ h₅ h₆

end CfgSeries

end Contraction.AtOne
