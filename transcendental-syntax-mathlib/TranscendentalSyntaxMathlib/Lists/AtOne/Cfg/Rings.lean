import Mathlib.Logic.Equiv.Fin.Rotate
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.LiteralFree
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.LiteralTests
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Suprema
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Wires

/-!
# Rings of exponentials of clauses of two literals at 1

Paper III (Logic) at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`,
`app-proofs-configurations.tex`, step (S5) (Lemma J): "a component with a cycle gives `∞`", for
one cycle. On a cycle of `k` blocks with distinct leaves `ι_i ≠ o_i` in the block `i`, the
exponentials of the clause `[ι_i^{a_i}(y), o_i^{b_i}(y)]` in each block and of the wire
`[o_i^{-b_i}(y), ι_{i+1}^{-a_{i+1}}(y)]` from each block to the next form a ring; executing all its
leaves gives `∞ [ ]`. The paper counts the `(n!)^{2k}` solvable bijections of `n` copies of the
ring against their weight `(n!)^{-2k}`, at once; here the leaves are executed one at a time, by
(E1) and (E2), each merge by the gadget law of `Cfg/Wires.lean`, and the loop by its count of `n!`
bijections.

* **Clauses of two literals** (`CfgRings.pairConfiguration`, `CfgRings.pow_pairConfiguration`):
  `[a^r(y), b^t(y)]`, whose `n`th power is the family of the literals `a^r(y_j)` and `b^t(y_j)`,
  `j < n`: the gadgets on `a` for the template `u ↦ b^t(u)` (`CfgWires.ofFamily_gadgets`).
* **Merging** (`CfgSeries.expect_exp_mul_exp_pair`): executing `a` beside
  `e^{[a^t(y), b^r(y)]}` and `e^{[a^{-t}(y), c^{r'}(y)]}`, for `b ≠ a` and `c ≠ a`, gives
  `e^{[c^{r'}(y), b^r(y)]}`: the second clause is the gadget of `u ↦ c^{r'}(u)` on `a`, which
  turns each `a^t(y_j)` into `c^{r'}(y_j)` (`CfgSeries.expect_ofFamily_mul_exp_gadget`).
* **The loop** (`CfgRings.expectCount_pow_loop`, `CfgSeries.expect_exp_loop`): the closed
  solvable matchings on `a` of `[a^t(y), a^{-t}(y)]^n` are the `n!` bijections between its
  literals of the two signs (`CfgWires.exists_eq_matching`), each solvable, as every argument is
  a variable, and each with the contraction `[ ]`, as every item is matched; so executing `a` on
  `e^{[a^t(y), a^{-t}(y)]}` gives `∑_n (1/n!) n! [ ] = ∞ [ ]`.
* **Rings** (`CfgSeries.ringSeries`, `CfgSeries.expect_ringSeries_succ`,
  `CfgSeries.expect_ringSeries`): by induction on the number of blocks, executing the two leaves
  of the last block merges the exponentials of its clause and of the wires at its ends into the
  exponential of one wire from the block before it to the first block, which leaves a ring with
  one block fewer; one block is the exponential of a loop once its out leaf is executed.
* **Above a ring** (`CfgSeries.expect_apply_one_eq_top`): a series at least a positive multiple
  of a ring of `n ≥ 1` blocks with distinct leaves, all in `A`, executes on `A` to the weight `∞`
  at `[ ]`, as the expectation is monotone (`CfgSeries.expect_mono` of `Cfg/Suprema.lean`) and
  executing the other symbols of `A` keeps the weight at `[ ]`
  (`CfgSeries.le_expect_apply_of_free`). Step (S5) in `Cfg/Logic/CycleTests.lean` uses this
  lower bound, on one cycle, in place of the paper's exact count.
* **Lone literals and clauses** (`CfgRings.pow_literalConfiguration`,
  `CfgSeries.expect_exp_literal_mul_exp_pair`, `CfgSeries.supportedOn_heads_exp_pair`): the
  `n`th power of `[a^t(y)]` is the family of the literals `a^t(y_j)`
  (`CfgLiterals.ofFamily_lones`), so that executing `a` beside `e^{[a^t(y)]}` and
  `e^{[a^{-t}(y), c^r(y)]}`, for `c ≠ a`, gives `e^{[c^r(y)]}` by the same gadget law; and the
  literals of `e^{[a^r(y), b^t(y)]}` are `a^r` and `b^t`. The star tests of step (S5) meet the
  free points in this way.

Package declarations used: `Configuration`, `Configuration.mk`, `Configuration.mk_perm`,
`Configuration.ofFamily`, `Configuration.ofFamily_comp_equiv`, `Configuration.one_def` (from
`Lists/ConfigurationAlgebra/Configuration.lean`); `IsClosed`, `Item.head`, `residual`,
`solves_equations_iff`, `support` (from `Lists/ConfigurationAlgebra/Matching.lean`);
`solvableMatchings`, `mem_solvableMatchings` (from `Lists/ConfigurationAlgebra/Operator.lean`);
`Configuration.Free`, `Configuration.free_mul`, `Configuration.free_one`, `IsLiteralOn` (from
`Lists/ConfigurationAlgebra/Algebra.lean`); `listHeads`, `Configuration.heads`,
`Configuration.free_iff_heads`, `Configuration.heads_mul`, `Configuration.heads_one` (from
`Lists/AtOne/Series.lean`); `CfgLiterals.literalConfiguration`, `CfgLiterals.ofFamily_lones` (from
`Cfg/LiteralTests.lean`); `CfgSeries.le_expect_apply_of_free` (from `Cfg/LiteralFree.lean`);
`CfgSeries.le_def`, `CfgSeries.expect_mono` (from `Cfg/Suprema.lean`); `CfgSeries`, `CfgSeries.ext`,
`CfgSeries.one_apply_one`, `CfgSeries.single`, `CfgSeries.single_one_one`, `CfgSeries.exp`,
`CfgSeries.exp_single`, `CfgSeries.smul_apply`, `CfgSeries.smul_mul'`, `CfgSeries.tsum_apply`,
`CfgSeries.tsum_mul`, `CfgSeries.SupportedOn`, `CfgSeries.SupportedOn.exp`,
`CfgSeries.SupportedOn.mul`, `CfgSeries.SupportedOn.prod`, `CfgSeries.supportedOn_single` (from
`Cfg/Product.lean`); `CfgSeries.expect`, `CfgSeries.expect_expect`,
`CfgSeries.expect_mul_of_supportedOn`, `CfgSeries.expect_single`, `CfgSeries.expect_smul`,
`CfgSeries.expect_tsum`, `CfgSeries.ofCount_single`, `expectCount`, `expectCount_ofFamily` (from
`Cfg/Expectation.lean`); `CfgWires.gadgetConfiguration`, `CfgWires.gadgets`,
`CfgWires.ofFamily_gadgets`, `CfgWires.family`, `CfgWires.matching`, `CfgWires.mem_matching`,
`CfgWires.mem_support_matching`, `CfgWires.matching_injective`, `CfgWires.exists_eq_matching`,
`CfgWires.isMatching_matching`, `CfgWires.isClosed_matching`, `CfgWires.card_equiv_eq`,
`CfgSeries.expect_ofFamily_mul_exp_gadget` (from `Cfg/Wires.lean`). Core declarations used: `Item`,
`Item.literal`, `Literal.mk`, `Literal.sign`, `Literal.symbol`, `Sign`, `Sign.flip`,
`Sign.flip_flip`, `Term.var`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification GroundSemantics
open scoped ENNReal

universe u

namespace CfgRings

variable {S : Type u}

/-- **The clause of two literals** `[a^r(y), b^t(y)]`, with one variable. -/
def pairConfiguration (r : Sign) (a : S) (t : Sign) (b : S) : Configuration S :=
  Configuration.mk [.literal ⟨r, a, .var 0⟩, .literal ⟨t, b, .var 0⟩]

/-- The two literals of the clause in the other order. -/
theorem pairConfiguration_comm (r : Sign) (a : S) (t : Sign) (b : S) :
    pairConfiguration r a t b = pairConfiguration t b r a :=
  Configuration.mk_perm (List.Perm.swap _ _ [])

/-- The literals of the clause, as pairs of a sign and a symbol, are its two literals. -/
theorem heads_pairConfiguration {r t : Sign} {a b : S} {p : Sign × S} :
    p ∈ (pairConfiguration r a t b).heads ↔ p = (r, a) ∨ p = (t, b) := by
  simp [pairConfiguration, listHeads, Item.head, eq_comm]

/-- The clause has no literal on a set without its two symbols. -/
theorem free_pairConfiguration {X : Set S} {r t : Sign} {a b : S} (ha : a ∉ X) (hb : b ∉ X) :
    (pairConfiguration r a t b).Free X := by
  rw [Configuration.free_iff_heads]
  intro p hp
  rcases heads_pairConfiguration.1 hp with rfl | rfl
  exacts [ha, hb]

/-- The gadget of the sign `s` on `a` for the template `u ↦ b^t(u)` is the clause
`[a^{-s}(y), b^t(y)]`. -/
theorem gadgetConfiguration_literal (s : Sign) (a : S) (t : Sign) (b : S) :
    CfgWires.gadgetConfiguration s a (fun u => .literal ⟨t, b, u⟩) =
      pairConfiguration s.flip a t b :=
  rfl

/-- **Powers of the clause as a family**: `[a^t(y), b^r(y)]^n` is the family of the literals
`a^t(y_j)` and `b^r(y_j)`, `j < n`, the gadgets of `u ↦ b^r(u)` on `a`. -/
theorem pow_pairConfiguration (t : Sign) (a : S) (r : Sign) (b : S) (n : ℕ) :
    pairConfiguration t a r b ^ n = Configuration.ofFamily
      (Sum.elim (fun j : Fin n => Item.literal ⟨t, a, .var (0 + (j : ℕ))⟩)
        fun j : Fin n => Item.literal ⟨r, b, .var (0 + (j : ℕ))⟩) := by
  have h := CfgWires.ofFamily_gadgets (h := fun u => Item.literal ⟨r, b, u⟩) (fun _ _ => rfl)
    (fun _ => rfl) t.flip a 0 n
  rw [CfgWires.gadgets, gadgetConfiguration_literal, Sign.flip_flip] at h
  exact h.symm

/-- **Powers of a lone literal as a family** with no other item: `[a^t(y)]^n` is the family of the
literals `a^t(y_j)`, `j < n`, beside the empty family. -/
theorem pow_literalConfiguration (t : Sign) (a : S) (n : ℕ) :
    CfgLiterals.literalConfiguration t a ^ n = Configuration.ofFamily
      (Sum.elim (fun j : Fin n => Item.literal ⟨t, a, .var (0 + (j : ℕ))⟩)
        (Fin.elim0 : Fin 0 → Item S)) := by
  rw [← CfgLiterals.ofFamily_lones t a 0 n, ← Configuration.ofFamily_comp_equiv
    (Equiv.sumEmpty (Fin n) (Fin 0))]
  congr 1
  funext x
  rcases x with j | j
  · rfl
  · exact j.elim0

/-- The family of the loop `[a^t(y), a^{-t}(y)]^n`, with the literals `a^t(y_j)` first, no other
item, and the lone literals `a^{-t}(y_j)`. -/
theorem pow_loop_eq_ofFamily_family (t : Sign) (a : S) (n : ℕ) :
    pairConfiguration t a t.flip a ^ n = Configuration.ofFamily
      (CfgWires.family t a (fun i : Fin n => .var (0 + (i : ℕ))) (Empty.elim : Empty → Item S)
        fun j : Fin n => 0 + (j : ℕ)) := by
  rw [pow_pairConfiguration, ← Configuration.ofFamily_comp_equiv
    (Equiv.sumCongr (Equiv.sumEmpty (Fin n) Empty) (Equiv.refl (Fin n)))]
  congr 1
  funext x
  rcases x with ((i | e) | j)
  · rfl
  · exact e.elim
  · rfl

/-- **The count of the loop**: the closed solvable matchings on `a` of `[a^t(y), a^{-t}(y)]^n`
are the `n!` bijections between its literals of the two signs, each solvable, as every argument
is a variable, and each with the contraction `[ ]`, as every item is matched. -/
theorem expectCount_pow_loop (t : Sign) (a : S) (n : ℕ) :
    expectCount {a} (pairConfiguration t a t.flip a ^ n) =
      n.factorial • Finsupp.single 1 1 := by
  classical
  have hg : ∀ p : Empty, ¬IsLiteralOn {a} ((Empty.elim : Empty → Item S) p) := fun p => p.elim
  rw [pow_loop_eq_ofFamily_family, expectCount_ofFamily]
  set fam := CfgWires.family t a (fun i : Fin n => .var (0 + (i : ℕ)))
    (Empty.elim : Empty → Item S) fun j : Fin n => 0 + (j : ℕ) with hfam
  have hset : ((solvableMatchings {a} fam).filter fun M => IsClosed {a} fam M) =
      Finset.univ.image (CfgWires.matching (μ := Empty) t) := by
    ext M
    simp only [Finset.mem_filter, mem_solvableMatchings, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨hM, -⟩, hcl⟩
      exact CfgWires.exists_eq_matching hg hM hcl
    · rintro ⟨β, rfl⟩
      refine ⟨⟨CfgWires.isMatching_matching hg β, fun _ => .var 0,
        solves_equations_iff.2 fun P hP => ?_⟩, CfgWires.isClosed_matching hg β⟩
      obtain ⟨i, rfl⟩ := CfgWires.mem_matching.1 hP
      cases t <;> rfl
  have hres : ∀ β : Fin n ≃ Fin n, residual fam (CfgWires.matching t β) = 1 := by
    intro β
    have hempty : IsEmpty {x // x ∉ support (CfgWires.matching (μ := Empty) t β)} :=
      ⟨fun ⟨x, hx⟩ => hx (by
        rw [CfgWires.mem_support_matching]
        rcases x with ((i | e) | j)
        exacts [Or.inl ⟨i, rfl⟩, e.elim, Or.inr ⟨j, rfl⟩])⟩
    rw [residual, Configuration.ofFamily, Finset.univ_eq_empty, Finset.empty_val,
      Multiset.map_zero, Configuration.one_def]
    rfl
  rw [hset, Finset.sum_image fun β _ β' _ h => CfgWires.matching_injective h,
    Finset.sum_congr rfl fun β _ => by rw [hres β], Finset.sum_const, Finset.card_univ,
    CfgWires.card_equiv_eq, ite_eq_left rfl, Fintype.card_fin]

/-- Configurations without a literal on `X` are closed under products. -/
theorem free_mul_of_free {X : Set S} :
    ∀ K K' : Configuration S, K.Free X → K'.Free X → (K * K').Free X :=
  fun _ _ hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩

/-- The rotation sends `i < n` to `i + 1`. -/
theorem finRotate_castSucc {n : ℕ} (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
  Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne, Fin.val_castSucc,
    Fin.val_succ])

/-- The values of a map on `Fin (n + 1)`: its last value and its values on `Fin n`. -/
theorem range_fin_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    Set.range f = insert (f (Fin.last n)) (Set.range (f ∘ Fin.castSucc)) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Function.comp]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j => exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

end CfgRings

namespace CfgSeries

variable {S : Type u}

open CfgRings

/-- **Merging two clauses at a symbol**: executing `a` beside `e^{[a^t(y), b^r(y)]}` and
`e^{[a^{-t}(y), c^{r'}(y)]}`, with `b ≠ a` and `c ≠ a`, gives `e^{[c^{r'}(y), b^r(y)]}`: at each
power, the second is the gadget of `u ↦ c^{r'}(u)` on `a`, which turns each `a^t(u)` into
`c^{r'}(u)`. -/
theorem expect_exp_mul_exp_pair {a b c : S} (hb : b ≠ a) (hc : c ≠ a) (t r r' : Sign) :
    expect {a} (exp (single (pairConfiguration t a r b) 1) *
        exp (single (pairConfiguration t.flip a r' c) 1)) =
      exp (single (pairConfiguration r' c r b) 1) := by
  rw [exp_single (pairConfiguration t a r b), tsum_mul, expect_tsum,
    exp_single (pairConfiguration r' c r b)]
  refine tsum_congr fun n => ?_
  rw [smul_mul', expect_smul, pow_pairConfiguration, ← gadgetConfiguration_literal,
    expect_ofFamily_mul_exp_gadget (h := fun u => Item.literal ⟨r', c, u⟩)
      (fun _ => hc) (fun _ _ => rfl) (fun _ => rfl) t (fun j : Fin n => .var (0 + (j : ℕ)))
      (fun j : Fin n => Item.literal ⟨r, b, .var (0 + (j : ℕ))⟩) fun _ => hb,
    pow_pairConfiguration]

/-- **A lone literal merged with a clause**: executing `a` beside `e^{[a^t(y)]}` and
`e^{[a^{-t}(y), c^r(y)]}`, with `c ≠ a`, gives `e^{[c^r(y)]}`: at each power, the clause is the
gadget of `u ↦ c^r(u)` on `a`, which turns each `a^t(y_j)` into `c^r(y_j)`. -/
theorem expect_exp_literal_mul_exp_pair {a c : S} (hc : c ≠ a) (t r : Sign) :
    expect {a} (exp (single (CfgLiterals.literalConfiguration t a) 1) *
        exp (single (pairConfiguration t.flip a r c) 1)) =
      exp (single (CfgLiterals.literalConfiguration r c) 1) := by
  rw [exp_single (CfgLiterals.literalConfiguration t a), tsum_mul, expect_tsum,
    exp_single (CfgLiterals.literalConfiguration r c)]
  refine tsum_congr fun n => ?_
  rw [smul_mul', expect_smul, pow_literalConfiguration, ← gadgetConfiguration_literal,
    expect_ofFamily_mul_exp_gadget (h := fun u => Item.literal ⟨r, c, u⟩)
      (fun _ => hc) (fun _ _ => rfl) (fun _ => rfl) t (fun j : Fin n => .var (0 + (j : ℕ)))
      (Fin.elim0 : Fin 0 → Item S) fun j => j.elim0,
    pow_literalConfiguration]

/-- **The loop gives `∞ [ ]`**: executing `a` on `e^{[a^t(y), a^{-t}(y)]}` gives
`∑_n (1/n!) n! [ ] = ∞ [ ]`. -/
theorem expect_exp_loop (t : Sign) (a : S) :
    expect {a} (exp (single (pairConfiguration t a t.flip a) 1)) = (⊤ : ℝ≥0∞) • 1 := by
  rw [exp_single, expect_tsum]
  simp only [expect_smul, expect_single, one_smul, expectCount_pow_loop, map_nsmul,
    ofCount_single, Nat.cast_one]
  have h : ∀ n : ℕ, ((n.factorial : ℝ≥0∞))⁻¹ • (n.factorial • single (1 : Configuration S) 1) =
      (1 : CfgSeries S) := fun n => by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _),
      one_smul, single_one_one]
  simp only [h]
  ext E
  rw [tsum_apply, smul_apply]
  by_cases hE : (1 : CfgSeries S) E = 0
  · rw [hE, tsum_zero, mul_zero]
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hE, ENNReal.top_mul hE]

/-- The exponential of the clause has no literal on a set without its two symbols. -/
theorem supportedOn_exp_pair {X : Set S} {r t : Sign} {a b : S} (ha : a ∉ X) (hb : b ∉ X) :
    (exp (single (pairConfiguration r a t b) 1)).SupportedOn (Configuration.Free X) :=
  SupportedOn.exp free_mul_of_free (Configuration.free_one _)
    (supportedOn_single (free_pairConfiguration ha hb) 1)

/-- The literals of the exponential of the clause are those of the clause. -/
theorem supportedOn_heads_exp_pair (r : Sign) (a : S) (t : Sign) (b : S) :
    (exp (single (pairConfiguration r a t b) 1)).SupportedOn
      fun K => K.heads ⊆ {(r, a), (t, b)} :=
  SupportedOn.exp (fun K K' hK hK' => by
      rw [Configuration.heads_mul]
      exact Set.union_subset hK hK')
    (by rw [Configuration.heads_one]; exact Set.empty_subset _)
    (supportedOn_single (fun p hp => by
      rcases heads_pairConfiguration.1 hp with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl) 1)

/-- **The series of a ring** of `n` blocks: the product of the exponentials of the clause
`[ι_i^{a_i}(y), o_i^{b_i}(y)]` in each block `i` and of the wire
`[o_i^{-b_i}(y), ι_{i+1}^{-a_{i+1}}(y)]` from each block to the next, `i + 1` taken modulo `n`. -/
noncomputable def ringSeries {n : ℕ} (ι o : Fin n → S) (a b : Fin n → Sign) : CfgSeries S :=
  (∏ i, exp (single (pairConfiguration (a i) (ι i) (b i) (o i)) 1)) *
    ∏ i, exp (single (pairConfiguration (b i).flip (o i) (a (finRotate n i)).flip
      (ι (finRotate n i))) 1)

/-- **A ring gives `∞ [ ]`**: executing all the leaves of a ring of `k + 1` blocks, which are
distinct, gives `∞ [ ]`. By induction on `k`: executing the two leaves of the last block merges
the exponentials of its clause and of the wires at its ends into the exponential of one wire from
the block before it to the first block (`expect_exp_mul_exp_pair`), which leaves a ring with one
block fewer; one block is the exponential of a loop once its out leaf is executed
(`expect_exp_loop`). -/
theorem expect_ringSeries_succ : ∀ {k : ℕ} (ι o : Fin (k + 1) → S) (a b : Fin (k + 1) → Sign),
    Function.Injective (Sum.elim ι o) →
      expect (Set.range ι ∪ Set.range o) (ringSeries ι o a b) = (⊤ : ℝ≥0∞) • 1
  | 0, ι, o, a, b, hinj => by
    have hio : ι 0 ≠ o 0 := fun h => Sum.inl_ne_inr (hinj (a₁ := .inl 0) (a₂ := .inr 0) h)
    rw [ringSeries, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_zero,
      Fin.prod_univ_zero, one_mul, one_mul, finRotate_last, range_fin_succ ι, range_fin_succ o,
      Set.range_eq_empty (ι ∘ Fin.castSucc), Set.range_eq_empty (o ∘ Fin.castSucc),
      insert_empty_eq, insert_empty_eq, Fin.last_zero, Set.union_comm, ← expect_expect,
      pairConfiguration_comm (a 0), expect_exp_mul_exp_pair hio hio]
    have h := expect_exp_loop (a 0).flip (ι 0)
    rwa [Sign.flip_flip] at h
  | k + 1, ι, o, a, b, hinj => by
    have hne : ∀ x y : Fin (k + 1 + 1) ⊕ Fin (k + 1 + 1), x ≠ y →
        Sum.elim ι o x ≠ Sum.elim ι o y :=
      fun x y h e => h (hinj e)
    have hcs : ∀ i : Fin (k + 1), i.castSucc ≠ Fin.last (k + 1) :=
      fun i => (Fin.castSucc_lt_last i).ne
    have hιι : ∀ i : Fin (k + 1), ι i.castSucc ∉ ({ι (Fin.last (k + 1))} : Set S) :=
      fun i h => hne (.inl _) (.inl _) (fun h' => hcs i (Sum.inl_injective h')) h
    have hoo : ∀ i : Fin (k + 1), o i.castSucc ∉ ({o (Fin.last (k + 1))} : Set S) :=
      fun i h => hne (.inr _) (.inr _) (fun h' => hcs i (Sum.inr_injective h')) h
    have hιo : ∀ i j : Fin (k + 1 + 1), ι i ∉ ({o j} : Set S) :=
      fun i j h => hne (.inl _) (.inr _) Sum.inl_ne_inr h
    have hoι : ∀ i j : Fin (k + 1 + 1), o i ∉ ({ι j} : Set S) :=
      fun i j h => hne (.inr _) (.inl _) Sum.inr_ne_inl h
    have h0 : ι 0 ∉ ({ι (Fin.last (k + 1))} : Set S) := by
      have := hιι 0
      rwa [Fin.castSucc_zero] at this
    have hinj' : Function.Injective (Sum.elim (ι ∘ Fin.castSucc) (o ∘ Fin.castSucc)) := by
      rw [← Sum.elim_comp_map]
      exact hinj.comp (Sum.map_injective.2 ⟨Fin.castSucc_injective _, Fin.castSucc_injective _⟩)
    have IH := expect_ringSeries_succ (ι ∘ Fin.castSucc) (o ∘ Fin.castSucc) (a ∘ Fin.castSucc)
      (b ∘ Fin.castSucc) hinj'
    -- the stars and wires away from the last block
    have hY1 : ((∏ i : Fin (k + 1), exp (single (pairConfiguration (a i.castSucc) (ι i.castSucc)
          (b i.castSucc) (o i.castSucc)) 1)) *
        ∏ j : Fin k, exp (single (pairConfiguration (b j.castSucc.castSucc).flip
          (o j.castSucc.castSucc) (a j.succ.castSucc).flip (ι j.succ.castSucc)) 1)).SupportedOn
        (Configuration.Free {ι (Fin.last (k + 1))}) ∧
      ((∏ i : Fin (k + 1), exp (single (pairConfiguration (a i.castSucc) (ι i.castSucc)
          (b i.castSucc) (o i.castSucc)) 1)) *
        ∏ j : Fin k, exp (single (pairConfiguration (b j.castSucc.castSucc).flip
          (o j.castSucc.castSucc) (a j.succ.castSucc).flip (ι j.succ.castSucc)) 1)).SupportedOn
        (Configuration.Free {o (Fin.last (k + 1))}) :=
      ⟨(SupportedOn.prod free_mul_of_free (Configuration.free_one _) _ fun i _ =>
          supportedOn_exp_pair (hιι i) (hoι _ _)).mul free_mul_of_free
        (SupportedOn.prod free_mul_of_free (Configuration.free_one _) _ fun j _ =>
          supportedOn_exp_pair (hoι _ _) (hιι _)),
        (SupportedOn.prod free_mul_of_free (Configuration.free_one _) _ fun i _ =>
          supportedOn_exp_pair (hιo _ _) (hoo i)).mul free_mul_of_free
        (SupportedOn.prod free_mul_of_free (Configuration.free_one _) _ fun j _ =>
          supportedOn_exp_pair (hoo _) (hιo _ _))⟩
    have hWL : (exp (single (pairConfiguration (b (Fin.last (k + 1))).flip (o (Fin.last (k + 1)))
        (a 0).flip (ι 0)) 1)).SupportedOn (Configuration.Free {ι (Fin.last (k + 1))}) :=
      supportedOn_exp_pair (hoι _ _) h0
    -- the big ring, split at its last block
    have hZ : ringSeries ι o a b =
        ((∏ i : Fin (k + 1), exp (single (pairConfiguration (a i.castSucc) (ι i.castSucc)
          (b i.castSucc) (o i.castSucc)) 1)) *
          ∏ j : Fin k, exp (single (pairConfiguration (b j.castSucc.castSucc).flip
            (o j.castSucc.castSucc) (a j.succ.castSucc).flip (ι j.succ.castSucc)) 1)) *
        (exp (single (pairConfiguration (b (Fin.last (k + 1))).flip (o (Fin.last (k + 1)))
            (a 0).flip (ι 0)) 1) *
          (exp (single (pairConfiguration (a (Fin.last (k + 1))) (ι (Fin.last (k + 1)))
              (b (Fin.last (k + 1))) (o (Fin.last (k + 1)))) 1) *
            exp (single (pairConfiguration (a (Fin.last (k + 1))).flip (ι (Fin.last (k + 1)))
              (b (Fin.last k).castSucc).flip (o (Fin.last k).castSucc)) 1))) := by
      rw [pairConfiguration_comm (a (Fin.last (k + 1))).flip]
      simp only [ringSeries, Fin.prod_univ_castSucc, finRotate_last, finRotate_castSucc,
        Fin.succ_castSucc, Fin.succ_last, Nat.succ_eq_add_one]
      ring
    -- the small ring
    have hsmall : ringSeries (ι ∘ Fin.castSucc) (o ∘ Fin.castSucc) (a ∘ Fin.castSucc)
        (b ∘ Fin.castSucc) =
        ((∏ i : Fin (k + 1), exp (single (pairConfiguration (a i.castSucc) (ι i.castSucc)
          (b i.castSucc) (o i.castSucc)) 1)) *
          ∏ j : Fin k, exp (single (pairConfiguration (b j.castSucc.castSucc).flip
            (o j.castSucc.castSucc) (a j.succ.castSucc).flip (ι j.succ.castSucc)) 1)) *
          exp (single (pairConfiguration (a 0).flip (ι 0) (b (Fin.last k).castSucc).flip
            (o (Fin.last k).castSucc)) 1) := by
      rw [pairConfiguration_comm (a 0).flip]
      simp only [ringSeries, Fin.prod_univ_castSucc, finRotate_last, finRotate_castSucc,
        Function.comp_apply, Fin.castSucc_zero]
      ring
    have hsets : Set.range ι ∪ Set.range o = ({ι (Fin.last (k + 1))} ∪ {o (Fin.last (k + 1))}) ∪
        (Set.range (ι ∘ Fin.castSucc) ∪ Set.range (o ∘ Fin.castSucc)) := by
      rw [range_fin_succ ι, range_fin_succ o]
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hsets, ← expect_expect, ← expect_expect {ι (Fin.last (k + 1))}, hZ,
      expect_mul_of_supportedOn hY1.1, expect_mul_of_supportedOn hWL,
      expect_exp_mul_exp_pair (Set.notMem_singleton_iff.1 (hoι _ _))
        (Set.notMem_singleton_iff.1 (hoι _ _)),
      pairConfiguration_comm (b (Fin.last k).castSucc).flip,
      mul_comm (exp (single (pairConfiguration (b (Fin.last (k + 1))).flip
        (o (Fin.last (k + 1))) (a 0).flip (ι 0)) 1)),
      expect_mul_of_supportedOn hY1.2,
      expect_exp_mul_exp_pair (Set.notMem_singleton_iff.1 (hoo _))
        (Set.notMem_singleton_iff.1 (hιo _ _)), ← hsmall]
    exact IH

/-- **A ring gives `∞ [ ]`**, for every number `n ≥ 1` of blocks. -/
theorem expect_ringSeries {n : ℕ} (hn : 0 < n) (ι o : Fin n → S) (a b : Fin n → Sign)
    (hinj : Function.Injective (Sum.elim ι o)) :
    expect (Set.range ι ∪ Set.range o) (ringSeries ι o a b) = (⊤ : ℝ≥0∞) • 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact expect_ringSeries_succ ι o a b hinj

/-- **Above a ring, the weight at `[ ]` is `∞`**: if a series `Z` is at least a positive multiple
of a ring of `n ≥ 1` blocks with distinct leaves, all of them in `A`, then executing `A` on `Z`
gives the weight `∞` at `[ ]`. The ring executes to `∞ [ ]` on its leaves (`expect_ringSeries`),
and executing the other symbols of `A` keeps the weight at `[ ]`, which has no literal
(`le_expect_apply_of_free`). -/
theorem expect_apply_one_eq_top {n : ℕ} (hn : 0 < n) {ι o : Fin n → S} (a b : Fin n → Sign)
    (hinj : Function.Injective (Sum.elim ι o)) {A : Set S}
    (hA : Set.range ι ∪ Set.range o ⊆ A) {Z : CfgSeries S}
    (hZ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • ringSeries ι o a b ≤ Z) : expect A Z 1 = ⊤ := by
  obtain ⟨c, hc, hle⟩ := hZ
  have h1 : (⊤ : ℝ≥0∞) ≤ expect A (ringSeries ι o a b) 1 := by
    rw [← Set.union_eq_right.2 hA, ← expect_expect]
    calc (⊤ : ℝ≥0∞) = expect (Set.range ι ∪ Set.range o) (ringSeries ι o a b) 1 := by
          rw [expect_ringSeries hn ι o a b hinj, smul_apply, one_apply_one, mul_one]
      _ ≤ _ := le_expect_apply_of_free _ (Configuration.free_one _)
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = c * ⊤ := (ENNReal.mul_top hc).symm
    _ ≤ c * expect A (ringSeries ι o a b) 1 := mul_le_mul' le_rfl h1
    _ = expect A (c • ringSeries ι o a b) 1 := by rw [expect_smul, smul_apply]
    _ ≤ expect A Z 1 := le_def.1 (expect_mono A hle) 1

end CfgSeries

end Contraction.AtOne
