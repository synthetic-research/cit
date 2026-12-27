import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.GroundPairs
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.SlackInterpretations
import TranscendentalSyntaxMathlib.UniformPoints.LinkingComposites

/-!
# The ladder of the converse of Theorem 8.29(2)

Paper III (Logic) at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (2),
`app-proofs-configurations.tex`: "Interpret every atom by the *ladder* `Lad_s := (({a},
e^{w_a}), {p_i}, {q_j})`, with pairwise distinct ground terms `c_ij`, `i, j ∈ ℤ`,
`p_i := ∑_j s^{[i > j]} [a⁺(c_ij)]` and `q_j := ∑_i s^{[i ≤ j]} [a⁻(c_ij)]`; as
`q_j ∘ p_i = s`, it is slack at `=s`. Read the code `c_ij` as the pair `(P, T) := (i, j)` at a
positive leaf and `(j + 1, i)` at a negative one: a leaf point fixes `P` and has the weight
`s^{[P > T]}` at each `T`, a leaf test fixes `T` and has the weight `s^{[P ≤ T]}`"; and, at the
end, "`λ^{1 - χ} s^{χ - 1} p_{P_o}` must be a point `p_j`: the codes give `j = P_o`, and the
weight at a `T ≥ j` gives `λ^{1 - χ} s^{χ - 1} = [ ]`". Here `s` is any series `σ` without
literals that the focus accepts, the paper's scalar.

* **The codes** (`CfgMixNets.ladderCode`, `CfgMixNets.vars_ladderCode`,
  `CfgMixNets.ladderCode_inj`): the code of `(P, T)` at a leaf of the sign `+` is the numeral
  over `o` of the number of `(P, T)`, and at a leaf of the sign `-` that of `(T, P - 1)`: the
  paper's `c_ij`, read as `(i, j)` at a positive leaf and as `(j + 1, i)` at a negative one. The
  codes are ground terms, different at different pairs. The numerals
  (`CfgMixNets.ladderNumeral`, `CfgMixNets.vars_ladderNumeral`,
  `CfgMixNets.ladderNumeral_injective`) copy `Contraction.AtOne.numeral` of
  `Lists/AtOne/Logic/Wires.lean`, with its two lemmas: the import boundary keeps
  `Lists/AtOne/Logic` out of `Lists/AtOne/Cfg/Logic`. The plan is to move `numeral` to
  `Lists/AtOne` in a later consolidation, and to drop this copy then.
* **Leaf points and leaf tests** (`CfgMixNets.ladderPoint`, `CfgMixNets.ladderTest`):
  `ladderPoint σ o a t P := ∑_T σ^{[T < P]} [a^t(c(P, T))]` and
  `ladderTest σ o a t T := ∑_P σ^{[P ≤ T]} [a^{-t}(c(P, T))]`, with the codes of the sign `t`. At
  `+` they are the paper's `p_P` and `q_T`. At `-`, a leaf point is a test of `+` and a leaf test
  a point of `+` (`CfgMixNets.ladderTest_pos`, `CfgMixNets.ladderPoint_pos`), shifted as the
  paper's reading `(j + 1, i)` says. Their literals are `a^t` and `a^{-t}`
  (`CfgMixNets.hasLiteral_ladderPoint`, `CfgMixNets.hasLiteral_ladderTest`), and renaming the
  symbol renames `a` and keeps the codes and the weights (`CfgMixNets.relabel_ladderPoint`,
  `CfgMixNets.relabel_ladderTest`).
* **The meets** (`CfgMixNets.expect_ladderPoint_mul_single`,
  `CfgMixNets.expect_ladderPoint_mul_ladderTest`): "`q_j ∘ p_i = s`". By the ground pairs of
  `Cfg/GroundPairs.lean` and the codes, a leaf point `P` meets the ground literal of the code
  `(j, T)` of the opposite sign in `[P = j] σ^{[T < P]}`, and a leaf test `T` in `σ`: exactly one
  of `T < P` and `P ≤ T` holds.
* **The ladder in the class** (`CfgMixNets.ladderType`, `CfgMixNets.side_ladderType`,
  `CfgMixNets.leaf_ladderType`, `CfgMixNets.ladderInterpretation`,
  `CfgMixNets.ladderInterpretation_mem`, `CfgMixNets.leafPoints_ladderInterpretation`,
  `CfgMixNets.leafTests_ladderInterpretation`, `CfgMixNets.exactLeafMeet_ladderInterpretation`):
  the ladder is a type of an atom of Definition 8.17 (`CfgSeries.AtomType`) at every focus that
  accepts `σ`, so typing every atom by it gives an interpretation of the class
  (`CfgSeries.slackInterpretations`). Its leaf points at a leaf `l` are the series
  `ladderPoint σ o l (s l) P` and its leaf tests the series `ladderTest σ o l (s l) T`, at either
  sign, and every leaf point meets every leaf test of its leaf in `σ`
  (`UniformPoints.SlackInterpretation.ExactLeafMeet`), as the composite law of
  `UniformPoints/LinkingComposites.lean` asks.
* **The extraction** (`CfgMixNets.eq_one_of_mul_prod_ladderPoint_eq`): "the codes give
  `j = P_o`, and the weight at a `T ≥ j` gives `λ^{1 - χ} s^{χ - 1} = [ ]`", for products of leaf
  points over any finite set `b` of leaves: for a series `c` without literals,
  `c · ∏_{l ∈ b} p_{k_l} = ∏_{l ∈ b} p_{j_l}` gives `c = [ ]` and `k = j` on `b`. The test
  `∏_{l ∈ b} [l^{-t_l}(c(j_l, T))]` at a `T` with `T ≥ k_l` and `T ≥ j_l` for every `l ∈ b`,
  executed one leaf at a time (`CfgSeries.expect_prod_mul`, from `UniformPoints.execute_sum_add`
  in the model; `CfgMixNets.expect_prod_ladderPoint_mul_prod_single`), gives
  `c · ∏_{l ∈ b} [k_l = j_l]` on the left and `[ ]` on the right. As the comparison is made for
  products of leaf points over a block, it needs no atom component.

Four general facts serve these: relabelling keeps sums and acts on single series and literals
(`CfgSeries.relabel_tsum`, `CfgSeries.relabel_single`, `CfgLiterals.relabel_literalOf`), and a
literal of a sum is a literal of a term (`CfgSeries.HasLiteral.of_tsum`,
`CfgSeries.hasLiteral_single_literalOf`).

Package declarations used: `CfgLiterals.literalOf`, `CfgLiterals.mem_heads_literalOf` (from
`Lists/AtOne/Cfg/LiteralTests.lean`); `CfgSeries.expect_mul_single_groundPair` (from
`Lists/AtOne/Cfg/GroundPairs.lean`); `CfgSeries`, `CfgSeries.single`,
`CfgSeries.single_apply_of_ne`, `CfgSeries.single_mul_single`, `CfgSeries.pushforward_tsum`,
`CfgSeries.pushforward_single`, `CfgSeries.exists_of_tsum_ne_zero`, `CfgSeries.tsum_mul`,
`CfgSeries.mul_tsum`, `CfgSeries.zero_apply`, `CfgSeries.one_apply_one`, `CfgSeries.SupportedOn`
(from `Lists/AtOne/Cfg/Product.lean`); `CfgSeries.expect`, `CfgSeries.expect_tsum`,
`CfgSeries.expect_mul_of_supportedOn` (from `Lists/AtOne/Cfg/Expectation.lean`); `Configuration`
(from `Lists/ConfigurationAlgebra/Configuration.lean`); `Configuration.Free` (from
`Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration.relabel` (from
`Lists/AtOne/Relabelling.lean`); `CfgSeries.relabel`, `CfgSeries.relabel_mul`,
`CfgSeries.relabel_of_supportedOn_free` (from `Lists/AtOne/Cfg/Relabelling.lean`);
`CfgSeries.HasLiteral`, `CfgSeries.HasLiteral.of_mul`, `CfgSeries.not_hasLiteral_one`,
`CfgSeries.supportedOn_free_of_not_hasLiteral`, `CfgSeries.execute_eq`,
`CfgSeries.instOneSetExecution` (from `Lists/AtOne/Cfg/Logic/ProductModel.lean`);
`CfgSeries.AtomType`, `CfgSeries.AtomType.side`, `CfgSeries.AtomType.leaf`,
`CfgSeries.slackInterpretation`, `CfgSeries.slackInterpretations` (from
`Lists/AtOne/Cfg/Logic/SlackInterpretations.lean`); `UniformPoints.SlackInterpretation`,
`UniformPoints.SlackInterpretation.leafPoints`, `UniformPoints.SlackInterpretation.leafTests` (from
`UniformPoints/Slack.lean`); `UniformPoints.execute_sum_add` (from
`UniformPoints/SlackBlockTests.lean`); `UniformPoints.SlackInterpretation.ExactLeafMeet` (from
`UniformPoints/LinkingComposites.lean`). Core declarations used: `Term`, `Term.symbol`, `Term.pair`,
`Term.vars`, `Sign`, `Sign.pos`, `Sign.neg`, `Sign.flip`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open UniformPoints (SlackInterpretation)
open scoped ENNReal

universe u w

/-! ## Relabelling, literals, and execution one leaf at a time -/

namespace CfgLiterals

variable {Sym : Type u}

/-- Relabelling renames the symbol of a single literal, and keeps its sign and argument. -/
theorem relabel_literalOf (ρ : Sym → Sym) (t : Sign) (a : Sym) (c : Term Sym) :
    (literalOf t a c).relabel ρ = literalOf t (ρ a) c :=
  rfl

end CfgLiterals

namespace CfgSeries

variable {Sym : Type u}

/-- Relabelling keeps all sums. -/
theorem relabel_tsum {ι : Type*} (ρ : Sym → Sym) (f : ι → CfgSeries Sym) :
    relabel ρ (∑' i, f i) = ∑' i, relabel ρ (f i) :=
  pushforward_tsum _ f

/-- Relabelling a series of one configuration relabels the configuration. -/
theorem relabel_single (ρ : Sym → Sym) (K : Configuration Sym) (w : ℝ≥0∞) :
    relabel ρ (single K w) = single (K.relabel ρ) w :=
  pushforward_single _ K w

/-- A literal of a sum is a literal of one of its terms. -/
theorem HasLiteral.of_tsum {ι : Type*} {f : ι → CfgSeries Sym} {a : Sym} {s : Sign}
    (h : HasLiteral (∑' i, f i) a s) : ∃ i, HasLiteral (f i) a s := by
  obtain ⟨E, hE, hp⟩ := h
  obtain ⟨i, hi⟩ := exists_of_tsum_ne_zero hE
  exact ⟨i, E, hi, hp⟩

/-- The literal of `[a^t(c)]`, with any weight, is `a^t`. -/
theorem hasLiteral_single_literalOf {t : Sign} {a : Sym} {c : Term Sym} {w : ℝ≥0∞} {b : Sym}
    {s : Sign} (h : HasLiteral (single (CfgLiterals.literalOf t a c) w) b s) :
    b = a ∧ s = t := by
  obtain ⟨E, hE, hp⟩ := h
  obtain rfl : E = CfgLiterals.literalOf t a c := by
    by_contra hne
    exact hE (single_apply_of_ne hne w)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (CfgLiterals.mem_heads_literalOf.1 hp)
  exact ⟨rfl, rfl⟩

/-- **Executing one leaf at a time**, under the product: if each `F l` has no literal on the other
symbols of `b`, and `c` none on `b`, then `E_b[(∏_{l ∈ b} F l) · c] = (∏_{l ∈ b} E_l[F l]) · c`;
`UniformPoints.execute_sum_add` in the model. -/
theorem expect_prod_mul [DecidableEq Sym] {b : Finset Sym} {F : Sym → CfgSeries Sym}
    (hF : ∀ l ∈ b, ∀ a ∈ b.erase l, ∀ t, ¬HasLiteral (F l) a t) {c : CfgSeries Sym}
    (hc : ∀ a ∈ b, ∀ t, ¬HasLiteral c a t) :
    expect ↑b ((∏ l ∈ b, F l) * c) = (∏ l ∈ b, expect {l} (F l)) * c := by
  have h := congrArg Additive.toMul (UniformPoints.execute_sum_add
    (Ser := Additive (CfgSeries Sym)) (B := b) (f := fun l => Additive.ofMul (F l))
    (fun l hl a ha t => hF l hl a ha t) (y := Additive.ofMul c) fun a ha t => hc a ha t)
  simpa only [execute_eq, toMul_add, toMul_sum, toMul_ofMul] using h

end CfgSeries

namespace CfgMixNets

variable {Sym : Type u}

/-! ## The codes -/

/-- **The numeral `k` over `n`**: `n` paired `k` times with itself on the left, a term without
variables. A copy of `Contraction.AtOne.numeral` of `Lists/AtOne/Logic/Wires.lean`, which the
import boundary keeps out of `Lists/AtOne/Cfg/Logic`. -/
def ladderNumeral (n : Sym) : ℕ → Term Sym
  | 0 => .symbol n
  | k + 1 => .pair (.symbol n) (ladderNumeral n k)

/-- The numerals have no variables. -/
theorem vars_ladderNumeral (n : Sym) : ∀ k, (ladderNumeral n k).vars = []
  | 0 => rfl
  | k + 1 => by rw [ladderNumeral, Term.vars, vars_ladderNumeral n k]; rfl

/-- Different numbers have different numerals. -/
theorem ladderNumeral_injective (n : Sym) : Function.Injective (ladderNumeral n) := by
  intro k k' h
  induction k generalizing k' with
  | zero =>
    cases k' with
    | zero => rfl
    | succ k' => cases h
  | succ k ih =>
    cases k' with
    | zero => cases h
    | succ k' =>
      rw [ladderNumeral, ladderNumeral, Term.pair.injEq] at h
      rw [ih h.2]

/-- **The code of the pair `(P, T)` at a leaf of the sign `t`** (Paper III at main 53df42cb, the
proof of Theorem 8.29(2): "read the code `c_ij` as the pair `(P, T) := (i, j)` at a positive leaf
and `(j + 1, i)` at a negative one"): the numeral over `o` of the number of `(P, T)` at `+`, and
of `(T, P - 1)` at `-`. -/
def ladderCode (o : Sym) : Sign → ℤ → ℤ → Term Sym
  | .pos, P, T => ladderNumeral o (Encodable.encode (P, T))
  | .neg, P, T => ladderNumeral o (Encodable.encode (T, P - 1))

/-- The codes are ground terms. -/
theorem vars_ladderCode (o : Sym) (t : Sign) (P T : ℤ) : (ladderCode o t P T).vars = [] := by
  cases t <;> exact vars_ladderNumeral o _

/-- **The codes are pairwise distinct**: at one sign, two codes are equal exactly when their pairs
are. -/
theorem ladderCode_inj {o : Sym} {t : Sign} {P T P' T' : ℤ} :
    ladderCode o t P T = ladderCode o t P' T' ↔ P = P' ∧ T = T' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  cases t with
  | pos => exact Prod.mk.inj (Encodable.encode_injective (ladderNumeral_injective o h))
  | neg =>
    obtain ⟨hT, hP⟩ := Prod.mk.inj (Encodable.encode_injective (ladderNumeral_injective o h))
    exact ⟨by omega, hT⟩

/-! ## Leaf points and leaf tests -/

/-- **The leaf point `P` of the sign `t` at `a`**: `∑_T σ^{[T < P]} [a^t(c(P, T))]`, with the
codes of the sign `t`; at `+`, the paper's `p_P`. -/
noncomputable def ladderPoint (σ : CfgSeries Sym) (o a : Sym) (t : Sign) (P : ℤ) :
    CfgSeries Sym :=
  ∑' T : ℤ, (if T < P then σ else 1) *
    CfgSeries.single (CfgLiterals.literalOf t a (ladderCode o t P T)) 1

/-- **The leaf test `T` of the sign `t` at `a`**: `∑_P σ^{[P ≤ T]} [a^{-t}(c(P, T))]`, with the
codes of the sign `t`; at `+`, the paper's `q_T`. -/
noncomputable def ladderTest (σ : CfgSeries Sym) (o a : Sym) (t : Sign) (T : ℤ) :
    CfgSeries Sym :=
  ∑' P : ℤ, (if P ≤ T then σ else 1) *
    CfgSeries.single (CfgLiterals.literalOf t.flip a (ladderCode o t P T)) 1

/-- **A test of the sign `+` is a point of the sign `-`**: `q_T` is the leaf point `T + 1` of a
negative leaf, the paper's reading `(j + 1, i)`. -/
theorem ladderTest_pos (σ : CfgSeries Sym) (o a : Sym) (T : ℤ) :
    ladderTest σ o a .pos T = ladderPoint σ o a .neg (T + 1) := by
  rw [ladderTest, ladderPoint]
  refine tsum_congr fun P => ?_
  have hc : ladderCode o .neg (T + 1) P = ladderCode o .pos P T := by
    show ladderNumeral o (Encodable.encode (P, T + 1 - 1)) =
      ladderNumeral o (Encodable.encode (P, T))
    rw [add_sub_cancel_right]
  have hw : (if P ≤ T then σ else 1) = (if P < T + 1 then σ else 1) := by
    by_cases h : P ≤ T
    · rw [ite_eq_left h, ite_eq_left (Int.lt_add_one_iff.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt Int.lt_add_one_iff.1 h)]
  rw [hw, hc]
  rfl

/-- **A point of the sign `+` is a test of the sign `-`**: `p_P` is the leaf test `P` of a negative
leaf, the paper's reading `(j + 1, i)`. -/
theorem ladderPoint_pos (σ : CfgSeries Sym) (o a : Sym) (P : ℤ) :
    ladderPoint σ o a .pos P = ladderTest σ o a .neg P := by
  rw [ladderPoint, ladderTest]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun T => ?_
  simp only [Equiv.coe_addRight]
  have hc : ladderCode o .neg (T + 1) P = ladderCode o .pos P T := by
    show ladderNumeral o (Encodable.encode (P, T + 1 - 1)) =
      ladderNumeral o (Encodable.encode (P, T))
    rw [add_sub_cancel_right]
  have hw : (if T < P then σ else 1) = (if T + 1 ≤ P then σ else 1) := by
    by_cases h : T < P
    · rw [ite_eq_left h, ite_eq_left (Int.add_one_le_iff.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt Int.add_one_le_iff.1 h)]
  rw [hw, hc]
  rfl

section Scalar

variable {σ : CfgSeries Sym} (hσ : ∀ a t, ¬CfgSeries.HasLiteral σ a t)
include hσ

/-- The weights `σ^{[·]}` have no literal. -/
theorem not_hasLiteral_ite (p : Prop) [Decidable p] (a : Sym) (t : Sign) :
    ¬CfgSeries.HasLiteral (if p then σ else 1) a t := by
  split_ifs
  · exact hσ a t
  · exact CfgSeries.not_hasLiteral_one a t

/-- The weights `σ^{[·]}` have no literal on any set of symbols. -/
theorem supportedOn_ite (p : Prop) [Decidable p] (R : Set Sym) :
    (if p then σ else 1 : CfgSeries Sym).SupportedOn (Configuration.Free R) :=
  CfgSeries.supportedOn_free_of_not_hasLiteral fun a _ t => not_hasLiteral_ite hσ p a t

/-- The literals of a leaf point of the sign `t` at `a` are `a^t`. -/
theorem hasLiteral_ladderPoint {o a : Sym} {t : Sign} {P : ℤ} {b : Sym} {s : Sign}
    (h : CfgSeries.HasLiteral (ladderPoint σ o a t P) b s) : b = a ∧ s = t := by
  obtain ⟨T, hT⟩ := CfgSeries.HasLiteral.of_tsum h
  rcases CfgSeries.HasLiteral.of_mul hT with h' | h'
  · exact absurd h' (not_hasLiteral_ite hσ _ b s)
  · exact CfgSeries.hasLiteral_single_literalOf h'

/-- The literals of a leaf test of the sign `t` at `a` are `a^{-t}`. -/
theorem hasLiteral_ladderTest {o a : Sym} {t : Sign} {T : ℤ} {b : Sym} {s : Sign}
    (h : CfgSeries.HasLiteral (ladderTest σ o a t T) b s) : b = a ∧ s = t.flip := by
  obtain ⟨P, hP⟩ := CfgSeries.HasLiteral.of_tsum h
  rcases CfgSeries.HasLiteral.of_mul hP with h' | h'
  · exact absurd h' (not_hasLiteral_ite hσ _ b s)
  · exact CfgSeries.hasLiteral_single_literalOf h'

/-- **Renaming a leaf point** renames its symbol and keeps its codes and weights. -/
theorem relabel_ladderPoint (ρ : Sym → Sym) (o a : Sym) (t : Sign) (P : ℤ) :
    CfgSeries.relabel ρ (ladderPoint σ o a t P) = ladderPoint σ o (ρ a) t P := by
  rw [ladderPoint, ladderPoint, CfgSeries.relabel_tsum]
  refine tsum_congr fun T => ?_
  rw [CfgSeries.relabel_mul, CfgSeries.relabel_of_supportedOn_free (supportedOn_ite hσ _ _) ρ,
    CfgSeries.relabel_single, CfgLiterals.relabel_literalOf]

/-- **Renaming a leaf test** renames its symbol and keeps its codes and weights. -/
theorem relabel_ladderTest (ρ : Sym → Sym) (o a : Sym) (t : Sign) (T : ℤ) :
    CfgSeries.relabel ρ (ladderTest σ o a t T) = ladderTest σ o (ρ a) t T := by
  rw [ladderTest, ladderTest, CfgSeries.relabel_tsum]
  refine tsum_congr fun P => ?_
  rw [CfgSeries.relabel_mul, CfgSeries.relabel_of_supportedOn_free (supportedOn_ite hσ _ _) ρ,
    CfgSeries.relabel_single, CfgLiterals.relabel_literalOf]

/-- **A leaf point against a ground literal**: the leaf point `P` meets the ground literal of the
code `(j, T)` of the opposite sign in `σ^{[T < P]}` when `P = j`, and in `0` otherwise. -/
theorem expect_ladderPoint_mul_single (o a : Sym) (t : Sign) (P j T : ℤ) :
    CfgSeries.expect {a} (ladderPoint σ o a t P *
        CfgSeries.single (CfgLiterals.literalOf t.flip a (ladderCode o t j T)) 1) =
      if P = j then (if T < P then σ else 1) else 0 := by
  classical
  have hterm : ∀ T', CfgSeries.expect {a} ((if T' < P then σ else 1) *
      CfgSeries.single (CfgLiterals.literalOf t a (ladderCode o t P T')) 1 *
      CfgSeries.single (CfgLiterals.literalOf t.flip a (ladderCode o t j T)) 1) =
      if P = j ∧ T' = T then (if T' < P then σ else 1) else 0 := by
    intro T'
    rw [mul_assoc, CfgSeries.single_mul_single, mul_one,
      CfgSeries.expect_mul_single_groundPair t (vars_ladderCode o t P T')
        (vars_ladderCode o t j T) (supportedOn_ite hσ _ _)]
    by_cases h : P = j ∧ T' = T
    · rw [ite_eq_left (ladderCode_inj.2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h (ladderCode_inj.1 h'), ite_eq_right h]
  rw [ladderPoint, CfgSeries.tsum_mul, CfgSeries.expect_tsum, tsum_congr hterm,
    tsum_eq_single T fun T' hT' => ite_eq_right fun h => hT' h.2]
  by_cases hPj : P = j
  · rw [ite_eq_left ⟨hPj, rfl⟩, ite_eq_left hPj]
  · rw [ite_eq_right fun h => hPj h.1, ite_eq_right hPj]

/-- **A leaf point meets a leaf test in `σ`** (Paper III at main 53df42cb, the proof of Theorem
8.29(2): "`q_j ∘ p_i = s`"): only the code `(P, T)` is common to both, with the weight
`σ^{[T < P]} σ^{[P ≤ T]} = σ`. -/
theorem expect_ladderPoint_mul_ladderTest (o a : Sym) (t : Sign) (P T : ℤ) :
    CfgSeries.expect {a} (ladderPoint σ o a t P * ladderTest σ o a t T) = σ := by
  classical
  have hterm : ∀ P', CfgSeries.expect {a} (ladderPoint σ o a t P *
      ((if P' ≤ T then σ else 1) *
        CfgSeries.single (CfgLiterals.literalOf t.flip a (ladderCode o t P' T)) 1)) =
      if P = P' then (if P' ≤ T then σ else 1) * (if T < P then σ else 1) else 0 := by
    intro P'
    rw [mul_left_comm, CfgSeries.expect_mul_of_supportedOn (supportedOn_ite hσ _ _),
      expect_ladderPoint_mul_single hσ]
    by_cases h : P = P'
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [ladderTest, CfgSeries.mul_tsum, CfgSeries.expect_tsum, tsum_congr hterm,
    tsum_eq_single P fun P' hP' => ite_eq_right (Ne.symm hP'), ite_eq_left rfl]
  by_cases h : P ≤ T
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), mul_one]
  · rw [ite_eq_right h, ite_eq_left (not_le.1 h), one_mul]

/-- **Products of leaf points against products of ground literals**: executing the leaves of `b`
in `∏_{l ∈ b} p_{k_l} · ∏_{l ∈ b} [l^{-t_l}(c(j_l, T))]` gives
`∏_{l ∈ b} [k_l = j_l] σ^{[T < k_l]}`, one leaf at a time. -/
theorem expect_prod_ladderPoint_mul_prod_single (o : Sym) (b : Finset Sym) (sg : Sym → Sign)
    (k j : Sym → ℤ) (T : ℤ) :
    CfgSeries.expect ↑b ((∏ l ∈ b, ladderPoint σ o l (sg l) (k l)) *
        ∏ l ∈ b, CfgSeries.single
          (CfgLiterals.literalOf (sg l).flip l (ladderCode o (sg l) (j l) T)) 1) =
      ∏ l ∈ b, (if k l = j l then (if T < k l then σ else 1) else 0) := by
  classical
  have h1 : (∏ l ∈ b, ladderPoint σ o l (sg l) (k l)) *
      ∏ l ∈ b, CfgSeries.single
        (CfgLiterals.literalOf (sg l).flip l (ladderCode o (sg l) (j l) T)) 1 =
      (∏ l ∈ b, (ladderPoint σ o l (sg l) (k l) * CfgSeries.single
        (CfgLiterals.literalOf (sg l).flip l (ladderCode o (sg l) (j l) T)) 1)) * 1 := by
    rw [Finset.prod_mul_distrib, mul_one]
  have hF : ∀ l ∈ b, ∀ a ∈ b.erase l, ∀ t', ¬CfgSeries.HasLiteral
      (ladderPoint σ o l (sg l) (k l) * CfgSeries.single
        (CfgLiterals.literalOf (sg l).flip l (ladderCode o (sg l) (j l) T)) 1) a t' := by
    intro l _ a ha t' h
    rcases CfgSeries.HasLiteral.of_mul h with h' | h'
    · exact (Finset.mem_erase.1 ha).1 (hasLiteral_ladderPoint hσ h').1
    · exact (Finset.mem_erase.1 ha).1 (CfgSeries.hasLiteral_single_literalOf h').1
  rw [h1, CfgSeries.expect_prod_mul hF fun a _ t' => CfgSeries.not_hasLiteral_one a t', mul_one]
  exact Finset.prod_congr rfl fun l _ =>
    expect_ladderPoint_mul_single hσ o l (sg l) (k l) (j l) T

/-- **The extraction** (Paper III at main 53df42cb, the proof of Theorem 8.29(2): "the codes give
`j = P_o`, and the weight at a `T ≥ j` gives `λ^{1 - χ} s^{χ - 1} = [ ]`"), for products of leaf
points over a finite set `b` of leaves: for a series `c` without literals,
`c · ∏_{l ∈ b} p_{k_l} = ∏_{l ∈ b} p_{j_l}` gives `c = [ ]` and `k = j` on `b`. The test is
`∏_{l ∈ b} [l^{-t_l}(c(j_l, T))]` at a `T` with `T ≥ k_l` and `T ≥ j_l` for every `l ∈ b`. -/
theorem eq_one_of_mul_prod_ladderPoint_eq {o : Sym} {c : CfgSeries Sym}
    (hc : ∀ a t, ¬CfgSeries.HasLiteral c a t) {b : Finset Sym} {sg : Sym → Sign}
    {k j : Sym → ℤ}
    (h : c * ∏ l ∈ b, ladderPoint σ o l (sg l) (k l) = ∏ l ∈ b, ladderPoint σ o l (sg l) (j l)) :
    c = 1 ∧ ∀ l ∈ b, k l = j l := by
  obtain ⟨T, hT⟩ : ∃ T : ℤ, ∀ l ∈ b, k l ≤ T ∧ j l ≤ T := by
    refine ⟨∑ l ∈ b, (|k l| + |j l|), fun l hl => ?_⟩
    have h1 : |k l| + |j l| ≤ ∑ l ∈ b, (|k l| + |j l|) :=
      Finset.single_le_sum (f := fun l => |k l| + |j l|)
        (fun i _ => add_nonneg (abs_nonneg (k i)) (abs_nonneg (j i))) hl
    exact ⟨(le_abs_self (k l)).trans ((le_add_of_nonneg_right (abs_nonneg (j l))).trans h1),
      (le_abs_self (j l)).trans ((le_add_of_nonneg_left (abs_nonneg (k l))).trans h1)⟩
  have key := congrArg (fun z => CfgSeries.expect ↑b (z * ∏ l ∈ b, CfgSeries.single
    (CfgLiterals.literalOf (sg l).flip l (ladderCode o (sg l) (j l) T)) 1)) h
  have hR : ∀ m : Sym → ℤ, (∀ l ∈ b, m l = j l ∧ m l ≤ T) →
      ∏ l ∈ b, (if m l = j l then (if T < m l then σ else 1) else 0) = 1 :=
    fun m hm => Finset.prod_eq_one fun l hl => by
      rw [ite_eq_left (hm l hl).1, ite_eq_right (not_lt.2 (hm l hl).2)]
  rw [mul_assoc, CfgSeries.expect_mul_of_supportedOn
      (CfgSeries.supportedOn_free_of_not_hasLiteral fun a _ t => hc a t),
    expect_prod_ladderPoint_mul_prod_single hσ, expect_prod_ladderPoint_mul_prod_single hσ,
    hR j fun l hl => ⟨rfl, (hT l hl).2⟩] at key
  have hkj : ∀ l ∈ b, k l = j l := by
    intro l hl
    by_contra hne
    have h0 : ∏ l ∈ b, (if k l = j l then (if T < k l then σ else 1) else 0) = 0 :=
      Finset.prod_eq_zero hl (ite_eq_right hne)
    rw [h0, mul_zero] at key
    have h1 := congrArg (fun z : CfgSeries Sym => z 1) key
    simp only [CfgSeries.zero_apply, CfgSeries.one_apply_one] at h1
    exact zero_ne_one h1
  refine ⟨?_, hkj⟩
  rwa [hR k fun l hl => ⟨hkj l hl, (hT l hl).1⟩, mul_one] at key

/-! ## The ladder in the class of Definition 8.17 -/

/-- **The ladder** (Paper III at main 53df42cb, the proof of Theorem 8.29(2): "`Lad_s := (({a},
e^{w_a}), {p_i}, {q_j})` ... as `q_j ∘ p_i = s`, it is slack at `=s`"), a type of an atom on `o`
at every focus `q` that accepts `σ`: its points are the leaf points of the sign `+` at `o`, and
its tests the leaf tests. -/
noncomputable def ladderType (q : CfgSeries Sym → Prop) (hqσ : q σ) (o : Sym) :
    CfgSeries.AtomType q o where
  points := Set.range (ladderPoint σ o o .pos)
  tests := Set.range (ladderTest σ o o .pos)
  hasLiteral_points := by
    rintro _ ⟨P, rfl⟩ a s h
    exact hasLiteral_ladderPoint hσ h
  hasLiteral_tests := by
    rintro _ ⟨T, rfl⟩ a s h
    exact hasLiteral_ladderTest hσ h
  meet := by
    rintro _ ⟨P, rfl⟩ _ ⟨T, rfl⟩
    rw [expect_ladderPoint_mul_ladderTest hσ]
    exact hqσ

/-- The series of the sign `t` of the ladder are the leaf points of the sign `t` at `o`. -/
theorem side_ladderType (q : CfgSeries Sym → Prop) (hqσ : q σ) (o : Sym) (t : Sign) :
    (ladderType hσ q hqσ o).side t = Set.range (ladderPoint σ o o t) := by
  cases t with
  | pos => rfl
  | neg =>
    show Set.range (ladderTest σ o o .pos) = _
    ext x
    constructor
    · rintro ⟨T, rfl⟩
      exact ⟨T + 1, (ladderTest_pos σ o o T).symm⟩
    · rintro ⟨P, rfl⟩
      exact ⟨P - 1, by rw [ladderTest_pos, sub_add_cancel]⟩

/-- The series of a leaf `l` of the sign `t` in the ladder, renamed `o ↦ l`, are the leaf points of
the sign `t` at `l`. -/
theorem leaf_ladderType [DecidableEq Sym] (q : CfgSeries Sym → Prop) (hqσ : q σ) (o l : Sym)
    (t : Sign) :
    (ladderType hσ q hqσ o).leaf l t =
      Set.range fun P => Additive.ofMul (ladderPoint σ o l t P) := by
  unfold CfgSeries.AtomType.leaf
  rw [side_ladderType, ← Set.range_comp]
  congr 1
  funext P
  rw [Function.comp_apply, relabel_ladderPoint hσ, Equiv.swap_apply_left]

end Scalar

/-- The leaf points of the opposite sign are the leaf tests, up to the shift of the code. -/
theorem range_ladderPoint_flip (σ : CfgSeries Sym) (o l : Sym) (t : Sign) :
    (Set.range fun P => Additive.ofMul (ladderPoint σ o l t.flip P)) =
      Set.range fun T => Additive.ofMul (ladderTest σ o l t T) := by
  cases t with
  | pos =>
    ext x
    constructor
    · rintro ⟨P, rfl⟩
      refine ⟨P - 1, ?_⟩
      show Additive.ofMul (ladderTest σ o l .pos (P - 1)) =
        Additive.ofMul (ladderPoint σ o l .neg P)
      rw [ladderTest_pos, sub_add_cancel]
    · rintro ⟨T, rfl⟩
      refine ⟨T + 1, ?_⟩
      show Additive.ofMul (ladderPoint σ o l .neg (T + 1)) =
        Additive.ofMul (ladderTest σ o l .pos T)
      rw [ladderTest_pos]
  | neg =>
    congr 1
    funext P
    show Additive.ofMul (ladderPoint σ o l .pos P) = Additive.ofMul (ladderTest σ o l .neg P)
    rw [ladderPoint_pos]

variable [DecidableEq Sym] {Atom : Type w} {σ : CfgSeries Sym}
  (hσ : ∀ a t, ¬CfgSeries.HasLiteral σ a t)

/-- **The ladder interpretation**: every atom has the ladder as its type, an interpretation of
Definition 8.17 at the focus `q` that accepts `σ`. -/
noncomputable def ladderInterpretation (q : CfgSeries Sym → Prop) (s : Sym → Sign) (o : Sym)
    (atom : Sym → Atom) (hqσ : q σ) :
    SlackInterpretation (fun x : Additive (CfgSeries Sym) => q (Additive.toMul x)) s :=
  CfgSeries.slackInterpretation q s o atom fun _ => ladderType hσ q hqσ o

/-- The ladder interpretation is in the class of Definition 8.17. -/
theorem ladderInterpretation_mem (q : CfgSeries Sym → Prop) (s : Sym → Sign) (o : Sym)
    (atom : Sym → Atom) (hqσ : q σ) :
    ladderInterpretation hσ q s o atom hqσ ∈ CfgSeries.slackInterpretations q s o atom :=
  ⟨fun _ => ladderType hσ q hqσ o, rfl⟩

/-- The leaf points of the ladder interpretation at a leaf `l` are the leaf points of the sign of
`l` at `l`. -/
theorem leafPoints_ladderInterpretation (q : CfgSeries Sym → Prop) (s : Sym → Sign) (o : Sym)
    (atom : Sym → Atom) (hqσ : q σ) (l : Sym) :
    (ladderInterpretation hσ q s o atom hqσ).leafPoints l =
      Set.range fun P => Additive.ofMul (ladderPoint σ o l (s l) P) :=
  leaf_ladderType hσ q hqσ o l (s l)

/-- The leaf tests of the ladder interpretation at a leaf `l` are the leaf tests of the sign of
`l` at `l`. -/
theorem leafTests_ladderInterpretation (q : CfgSeries Sym → Prop) (s : Sym → Sign) (o : Sym)
    (atom : Sym → Atom) (hqσ : q σ) (l : Sym) :
    (ladderInterpretation hσ q s o atom hqσ).leafTests l =
      Set.range fun T => Additive.ofMul (ladderTest σ o l (s l) T) := by
  show (ladderType hσ q hqσ o).leaf l (s l).flip = _
  rw [leaf_ladderType, range_ladderPoint_flip]

/-- **The ladder interpretation has exact leaf meets in `σ`**: every leaf point meets every leaf
test of its leaf in `σ`. -/
theorem exactLeafMeet_ladderInterpretation (q : CfgSeries Sym → Prop) (s : Sym → Sign) (o : Sym)
    (atom : Sym → Atom) (hqσ : q σ) :
    (ladderInterpretation hσ q s o atom hqσ).ExactLeafMeet (Additive.ofMul σ) := by
  intro l v hv x hx
  rw [leafPoints_ladderInterpretation] at hv
  rw [leafTests_ladderInterpretation] at hx
  obtain ⟨P, rfl⟩ := hv
  obtain ⟨T, rfl⟩ := hx
  rw [CfgSeries.execute_eq]
  exact congrArg Additive.ofMul (expect_ladderPoint_mul_ladderTest hσ o l (s l) P T)

end CfgMixNets

end Contraction.AtOne
