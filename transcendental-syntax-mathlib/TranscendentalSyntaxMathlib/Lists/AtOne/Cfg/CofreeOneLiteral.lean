import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.OneLiteral
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Bimonoids
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Convolution
import TranscendentalSyntaxMathlib.Algebra.KaroubiBimonoids
import TranscendentalSyntaxMathlib.Algebra.CofreeComonoids

/-!
# The cofree commutative comonoid on `(R, χ_1)`

Paper III (Logic) at main c21fa109, Theorem 8.7(1) (LOG-132), for every interface `R`, on series
at 1 in one set of symbols `Sym`, for `Sym` infinite, by convolution in the bimonoid `(R, id_R)`
of Kar(Cfg), not by Steps 4 to 6 of the proof: `(R, id_R)`, with the comonoid
`(R, [ ], e^{Δ_R})` and `χ_1 : (R, id_R) → (R, χ_1)`, is a cofree commutative comonoid on
`(R, χ_1)` (`KarCfg.cofreeOneLiteral`). The cofree extension of `f : Φ → (R, χ_1)` is the
convolution exponential of `f` followed by the inclusion of `(R, χ_1)` in `(R, id_R)`, which is
the paper's `Σ_n μ_R^{(n)} ∘ f^{⊗n} ∘ δ^{(n)} / n!` with `μ_R^{(n)}` the iterated multiplication
of `(R, id_R)` (`KarCfg.cofreeOneLiteral_lift_eq_sum`); for `Φ = (Q, id_Q)` it is `e^f`
(`KarCfg.cofreeOneLiteral_lift_f`).

* **`χ_1` against the bimonoid** (`InterfaceCfg.chiOne_comp_emptyTest`,
  `InterfaceCfg.emptyPoint_comp_chiOne`, `InterfaceCfg.merge_comp_chiOne`,
  `InterfaceCfg.chiOne_comp_expDiagonal`): `χ_1` followed by the counit, and the unit followed by
  `χ_1`, are `0`; `μ_R` followed by `χ_1` is `χ_1` on one copy and `[ ]` on the other, summed
  over the two copies, and so is `χ_1` followed by `e^{Δ_R}`. In Kar(Cfg), at `(R, id_R)`:
  `KarCfg.chiOneEnd_comp_counit`, `KarCfg.one_comp_chiOneEnd`, `KarCfg.mul_comp_chiOneEnd`,
  `KarCfg.chiOneEnd_comp_comul`.
* **The convolution product, read** (`InterfaceCfg.toSym_expDiagonal_comp_tensorHom_comp_merge`):
  `e^{Δ_Q} ≫ (f ⊗ g) ≫ μ_R` reads, along any placement, as the product of the readings; so the
  convolution exponential reads as the exponential of the reading (`KarCfg.convRead_convExp`).
* **The identity** (`KarCfg.convExp_chiOneEnd`): the convolution exponential of `χ_1` is
  `id_R`, which is `e^{w_R}` read along placements.
* **The cofree property**: the convolution exponential of `x : Φ → (R, id_R)` with
  `x ≫ χ_1 = x` is a morphism of comonoids (`KarCfg.convExp_isComonHom`) whose composite with
  `χ_1` is `x` (`KarCfg.convExp_comp_chiOneEnd`); and every morphism of comonoids `g` is the
  convolution exponential of `g ≫ χ_1` (`KarCfg.eq_convExp_of_isComonHom`).
* **Between interfaces** (`KarCfg.convExp_hom_f`): the convolution exponential of
  `x : (Q, id_Q) → (R, id_R)` is `e^x`. So the morphisms of comonoids from `(Q, id_Q)` to
  `(R, id_R)` are the `e^h` for the morphisms `h : Q → R` of `Prog` with `h ≫ χ_1 = h`
  (`KarCfg.eq_exponential_of_isComonHom`, `KarCfg.isComonHom_exponential`).

Not proved here: that the iterated multiplication is, up to unitors and bracketing, the paper's
`μ_R^{(n)}`, which Lean defines only for `n ≤ 2` (`Cfg/Bimonoids.lean`); and the description of
the morphisms `h` with `h ≫ χ_1 = h` as those with exactly one literal on `R` in each
configuration, so that the morphisms of comonoids are the exponentials of the morphisms of `Prog`
with one output. Read along placements, `h ≫ χ_1` is the part of `h` with one literal on `R`
(`InterfaceCfg.toSym_comp_chiOne`); the missing step goes from that reading to the
configurations of `h`, both ways.

Package declarations used: `CofreeCommComon`, `CofreeCommComon.lift`, `Comonoids.comulPow`,
`Comonoids.tensorPowMap` (from `Algebra/CofreeComonoids.lean`); `Convolution.commute`,
`Convolution.comul_counit_one_tensorHom`, `Convolution.comul_tensorHom_counit_one`,
`Convolution.mulPow`, `Convolution.mul_hom_eq`, `Convolution.postcomp`, `Convolution.pow_hom`,
`Convolution.unitLeft`, `Convolution.unitRight`, `Convolution.unitRight_mul_unitLeft` (from
`Algebra/Convolution.lean`); `KaroubiMonoidal.toKaroubi_comul_f`,
`KaroubiMonoidal.toKaroubi_counit_f`, `KaroubiMonoidal.toKaroubi_mul_f`,
`KaroubiMonoidal.toKaroubi_one_f` (from `Algebra/KaroubiBimonoids.lean`);
`KaroubiMonoidal.tensorHom_f'` (from `Algebra/KaroubiMonoidal.lean`); `Logic.sumElimEmbedding`,
`Logic.sumElimEmbedding_apply` (from `ExecutionRules/Rules.lean`); `InterfaceCfg.emptyPoint`,
`InterfaceCfg.emptyTest`, `InterfaceCfg.expDiagonal`, `InterfaceCfg.merge`,
`InterfaceCfg.toSym_comp_merge`, `InterfaceCfg.toSym_emptyPoint`, `InterfaceCfg.toSym_emptyTest`,
`InterfaceCfg.toSym_expDiagonal`, `InterfaceCfg.toSym_expDiagonal_comp`, `InterfaceCfg.toSym_merge`
(from `Lists/AtOne/Cfg/Bimonoids.lean`); `KarCfg.add_hom`, `KarCfg.convExp`, `KarCfg.convExp_add`,
`KarCfg.convExp_zero`, `KarCfg.convSum`, `KarCfg.convSum_eq_single`, `KarCfg.postcompAddHom`,
`KarCfg.postcompAddHom_convSum`, `KarCfg.postcompAddHom_hom`, `KarCfg.postcompAddHom_smul`,
`KarCfg.postcomp_convExp`, `KarCfg.precompAddHom`, `KarCfg.precompAddHom_hom`,
`KarCfg.precomp_convExp`, `KarCfg.smul_hom`, `KarCfg.tensorHom_zero` (from
`Lists/AtOne/Cfg/Convolution.lean`); `CfgSeries.expect_empty` (from
`Lists/AtOne/Cfg/Expectation.lean`); `InterfaceCfg`, `InterfaceCfg.comp_zero`,
`InterfaceCfg.exponential`, `InterfaceCfg.homEquivProg`, `InterfaceCfg.smul`, `InterfaceCfg.sum`,
`InterfaceCfg.toSym`, `InterfaceCfg.toSym_exponential`, `InterfaceCfg.toSym_injective`,
`InterfaceCfg.toSym_smul`, `InterfaceCfg.toSym_sum`, `InterfaceCfg.toSym_zero`, `InterfaceCfg.zero`,
`InterfaceCfg.zero_comp` (from `Lists/AtOne/Cfg/Interfaces.lean`); `KarCfg`, `KarCfg.comp_zero`,
`KarCfg.smul`, `KarCfg.sum`, `KarCfg.sum_f`, `KarCfg.zero`, `KarCfg.zero_comp`, `KarCfg.zero_f`
(from `Lists/AtOne/Cfg/Karoubi.lean`); `CfgSeries.literalCountPartOn`, `InterfaceCfg.chiOne`,
`InterfaceCfg.chiOne_comp_chiOne`, `InterfaceCfg.toSym_chiOne`, `InterfaceCfg.toSym_chiOne_comp`,
`InterfaceCfg.toSym_comp_chiOne`, `KarCfg.oneLiteral` (from `Lists/AtOne/Cfg/OneLiteral.lean`);
`InterfaceCfg.toSym_comp_at` (from `Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`,
`CfgSeries.SupportedOn`, `CfgSeries.SupportedOn.add`, `CfgSeries.exists_of_mul_ne_zero`,
`CfgSeries.exp`, `CfgSeries.exp_apply`, `CfgSeries.ext`, `CfgSeries.ofSeries_toSeries`,
`CfgSeries.one_apply_of_ne`, `CfgSeries.supportedOn_one`, `CfgSeries.supportedOn_single` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.relabel_mul`, `CfgSeries.relabel_relabel` (from
`Lists/AtOne/Cfg/Relabelling.lean`); `InterfaceCfg.extend_apply_of_ne`,
`InterfaceCfg.extend_apply_placement`, `InterfaceCfg.ne_unitPlacement`,
`InterfaceCfg.placementCopy`, `InterfaceCfg.placementCopy_ne`, `InterfaceCfg.tensorPlacement`,
`InterfaceCfg.toSym_eq_relabel`, `InterfaceCfg.toSym_tensorHom_at`, `InterfaceCfg.unitPlacement`,
`InterfaceCfg.unitPlacement_ne` (from `Lists/AtOne/Cfg/TensorPlacements.lean`);
`CfgSeries.SupportedOn.finsetSum`, `CfgSeries.relabel_add`, `CfgSeries.relabel_finsetSum`,
`CfgSeries.relabel_single_wire`, `CfgSeries.relabel_zero` (from `Lists/AtOne/Cfg/WireFans.lean`);
`CfgWires.wireConfiguration`, `Configuration.literalCount_wireConfiguration` (from
`Lists/AtOne/Cfg/Wires.lean`); `InterfaceCfg.toSym_id_at` (from `Lists/AtOne/Cfg/WiresAlong.lean`);
`Interface.exists_embedding_avoid`, the field `Interface.symbols` (from
`Lists/AtOne/Prog/Interfaces.lean`); `Configuration.literalCount`, `Configuration.literalCount_mul`,
`Configuration.literalCount_one` (from `Lists/AtOne/Series.lean`).

Core declarations used: `Sign`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

open TranscendentalSyntax CategoryTheory MonoidalCategory Idempotents Contraction.Logic
open Contraction.Convolution Contraction.KaroubiMonoidal
open scoped MonObj ComonObj ENNReal Contraction.AtOne.InterfaceCfg.Bimonoid

namespace Contraction.AtOne

universe u

namespace CfgSeries

variable {S : Type u}

/-- The unit has no part with one literal on the symbols `m a`. -/
theorem literalCountPartOn_one [DecidableEq S] {α : Type*} [Fintype α] (m : α → S) :
    literalCountPartOn m 1 (1 : CfgSeries S) = 0 := by
  ext K
  unfold literalCountPartOn
  split_ifs with hK
  · by_cases h1 : K = 1
    · subst h1
      simp [Configuration.literalCount_one] at hK
    · exact one_apply_of_ne h1
  · rfl

/-- **The part with one literal of an exponential**: when every configuration of `σ` has one
literal on the symbols `m a`, the part of `e^σ` with one literal there is `σ`. -/
theorem literalCountPartOn_exp [DecidableEq S] {α : Type*} [Fintype α] {m : α → S}
    {σ : CfgSeries S} (hσ : σ.SupportedOn fun K => ∑ a, K.literalCount (m a) = 1) :
    literalCountPartOn m 1 (exp σ) = σ := by
  have hpow : ∀ n : ℕ, (σ ^ n).SupportedOn fun K => ∑ a, K.literalCount (m a) = n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact supportedOn_one (by simp [Configuration.literalCount_one])
    | succ n ih =>
      rw [pow_succ]
      intro K hK
      obtain ⟨K₁, K₂, rfl, h₁, h₂⟩ := exists_of_mul_ne_zero hK
      simp only [Configuration.literalCount_mul, Finset.sum_add_distrib, ih K₁ h₁, hσ K₂ h₂]
  ext K
  unfold literalCountPartOn
  split_ifs with hK
  · rw [exp_apply, tsum_eq_single 1 fun n hn => ?_]
    · simp
    · have hz : (σ ^ n) K = 0 := by
        by_contra hne
        exact hn ((hpow n K hne).symm.trans hK)
      rw [hz, mul_zero]
  · by_contra hne
    exact hK (hσ K (Ne.symm hne))

/-- A wire from a symbol `x` apart from the `m b` to `m a` has one literal on the `m b`. -/
theorem sum_literalCount_wire_right [DecidableEq S] {α : Type*} [Fintype α] {m : α → S}
    (hm : Function.Injective m) (s : Sign) (x : S) (hx : ∀ b, x ≠ m b) (a : α) :
    ∑ b, (CfgWires.wireConfiguration s x (m a)).literalCount (m b) = 1 := by
  classical
  simp only [Configuration.literalCount_wireConfiguration]
  rw [Finset.sum_add_distrib, Finset.sum_eq_zero fun b _ => ite_eq_right (hx b)]
  simp only [hm.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true, zero_add]

/-- A wire from `m a` to a symbol `x` apart from the `m b` has one literal on the `m b`. -/
theorem sum_literalCount_wire_left [DecidableEq S] {α : Type*} [Fintype α] {m : α → S}
    (hm : Function.Injective m) (s : Sign) (x : S) (hx : ∀ b, x ≠ m b) (a : α) :
    ∑ b, (CfgWires.wireConfiguration s (m a) x).literalCount (m b) = 1 := by
  classical
  simp only [Configuration.literalCount_wireConfiguration]
  rw [Finset.sum_add_distrib, Finset.sum_eq_zero (s := Finset.univ)
    (f := fun b => if x = m b then 1 else 0) fun b _ => ite_eq_right (hx b)]
  simp only [hm.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero]

end CfgSeries

namespace InterfaceCfg

variable {Sym : Type u} [Infinite Sym]

/-- **The counit followed by the unit reads as `1`**, along any placement. -/
theorem toSym_emptyTest_comp_emptyPoint (Q R : InterfaceCfg Sym) (c : Q.symbols ↪ Sym)
    (d : R.symbols ↪ Sym) (h : ∀ a b, c a ≠ d b) :
    toSym (sumElimEmbedding c d h) (emptyTest Q ≫ emptyPoint R) = 1 := by
  have hu : Set.range (unitPlacement : (𝟙_ (InterfaceCfg Sym)).symbols ↪ Sym) = ∅ :=
    Set.range_eq_empty_iff.2 ⟨fun x => absurd x.2 (Finset.notMem_empty _)⟩
  rw [toSym_comp_at c unitPlacement d (ne_unitPlacement c) h (unitPlacement_ne d),
    toSym_emptyTest, toSym_emptyPoint, mul_one, hu, CfgSeries.expect_empty]

/-- **`χ_1` followed by the counit is zero.** -/
theorem chiOne_comp_emptyTest (R : InterfaceCfg Sym) :
    chiOne R ≫ emptyTest R = zero R (𝟙_ (InterfaceCfg Sym)) := by
  classical
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 2 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding (placementCopy E 0) unitPlacement (ne_unitPlacement _))
  rw [toSym_chiOne_comp (placementCopy E 0) (placementCopy E 1) unitPlacement
      (by disjoint_placements) _ (ne_unitPlacement _), toSym_emptyTest,
    CfgSeries.literalCountPartOn_one, CfgSeries.relabel_zero, toSym_zero]

/-- **The unit followed by `χ_1` is zero.** -/
theorem emptyPoint_comp_chiOne (R : InterfaceCfg Sym) :
    emptyPoint R ≫ chiOne R = zero (𝟙_ (InterfaceCfg Sym)) R := by
  classical
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 2 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding unitPlacement (placementCopy E 0) (unitPlacement_ne _))
  rw [toSym_comp_chiOne unitPlacement (placementCopy E 1) (placementCopy E 0)
      (unitPlacement_ne _) _ (by disjoint_placements), toSym_emptyPoint,
    CfgSeries.literalCountPartOn_one, CfgSeries.relabel_zero, toSym_zero]

/-- **`μ_R` followed by `χ_1`**: `χ_1` on one copy and the counit and the unit on the other,
summed over the two copies, followed by `μ_R`. -/
theorem merge_comp_chiOne (R : InterfaceCfg Sym) :
    merge R ≫ chiOne R = sum fun b : Bool =>
      bif b then (chiOne R ⊗ₘ (emptyTest R ≫ emptyPoint R)) ≫ merge R
      else ((emptyTest R ≫ emptyPoint R) ⊗ₘ chiOne R) ≫ merge R := by
  classical
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 6 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding
    (tensorPlacement (placementCopy E 0) (placementCopy E 1) (by disjoint_placements))
    (placementCopy E 2) (by disjoint_placements))
  rw [toSym_comp_chiOne _ (placementCopy E 3) (placementCopy E 2) (by disjoint_placements) _
      (by disjoint_placements), toSym_merge R (placementCopy E 3) (placementCopy E 0)
      (placementCopy E 1) (by disjoint_placements) (by disjoint_placements),
    CfgSeries.literalCountPartOn_exp ?_, toSym_sum, tsum_bool]
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [toSym_comp_merge (d₁ := placementCopy E 4) (d₂ := placementCopy E 5)
        (by disjoint_placements) (by disjoint_placements) (by disjoint_placements)
        (by disjoint_placements),
      toSym_comp_merge (d₁ := placementCopy E 4) (d₂ := placementCopy E 5)
        (by disjoint_placements) (by disjoint_placements) (by disjoint_placements)
        (by disjoint_placements),
      toSym_tensorHom_at (by disjoint_placements) (by disjoint_placements)
        (by disjoint_placements) (by disjoint_placements) (by disjoint_placements),
      toSym_tensorHom_at (by disjoint_placements) (by disjoint_placements)
        (by disjoint_placements) (by disjoint_placements) (by disjoint_placements),
      toSym_chiOne, toSym_chiOne, toSym_emptyTest_comp_emptyPoint,
      toSym_emptyTest_comp_emptyPoint, mul_one, one_mul, CfgSeries.relabel_add, add_comm]
    simp (disch := disjoint_placements) only [CfgSeries.relabel_finsetSum,
      CfgSeries.relabel_single_wire, extend_apply_placement, extend_apply_of_ne, id_eq]
  · refine CfgSeries.SupportedOn.add
      (CfgSeries.SupportedOn.finsetSum _ fun a _ => CfgSeries.supportedOn_single ?_ 1)
      (CfgSeries.SupportedOn.finsetSum _ fun a _ => CfgSeries.supportedOn_single ?_ 1)
    · exact CfgSeries.sum_literalCount_wire_right (placementCopy E 3).injective _ _
        (placementCopy_ne E (by decide) a) a
    · exact CfgSeries.sum_literalCount_wire_right (placementCopy E 3).injective _ _
        (placementCopy_ne E (by decide) a) a

/-- **`χ_1` followed by `e^{Δ_R}`**: `e^{Δ_R}` followed by `χ_1` on one copy and the counit and
the unit on the other, summed over the two copies. -/
theorem chiOne_comp_expDiagonal (R : InterfaceCfg Sym) :
    chiOne R ≫ expDiagonal R = sum fun b : Bool =>
      bif b then expDiagonal R ≫ (chiOne R ⊗ₘ (emptyTest R ≫ emptyPoint R))
      else expDiagonal R ≫ ((emptyTest R ≫ emptyPoint R) ⊗ₘ chiOne R) := by
  classical
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 6 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding (placementCopy E 0)
    (tensorPlacement (placementCopy E 1) (placementCopy E 2) (by disjoint_placements))
    (by disjoint_placements))
  rw [toSym_chiOne_comp (placementCopy E 0) (placementCopy E 3) _ (by disjoint_placements) _
      (by disjoint_placements), toSym_expDiagonal R (placementCopy E 3) (placementCopy E 1)
      (placementCopy E 2) (by disjoint_placements) (by disjoint_placements),
    CfgSeries.literalCountPartOn_exp ?_, toSym_sum, tsum_bool]
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [toSym_expDiagonal_comp (d₁ := placementCopy E 4) (d₂ := placementCopy E 5)
        (by disjoint_placements) (by disjoint_placements) (by disjoint_placements)
        (by disjoint_placements),
      toSym_expDiagonal_comp (d₁ := placementCopy E 4) (d₂ := placementCopy E 5)
        (by disjoint_placements) (by disjoint_placements) (by disjoint_placements)
        (by disjoint_placements),
      toSym_tensorHom_at (by disjoint_placements) (by disjoint_placements)
        (by disjoint_placements) (by disjoint_placements) (by disjoint_placements),
      toSym_tensorHom_at (by disjoint_placements) (by disjoint_placements)
        (by disjoint_placements) (by disjoint_placements) (by disjoint_placements),
      toSym_chiOne, toSym_chiOne, toSym_emptyTest_comp_emptyPoint,
      toSym_emptyTest_comp_emptyPoint, mul_one, one_mul, CfgSeries.relabel_add, add_comm]
    simp (disch := disjoint_placements) only [CfgSeries.relabel_finsetSum,
      CfgSeries.relabel_single_wire, extend_apply_placement, extend_apply_of_ne, id_eq]
  · refine CfgSeries.SupportedOn.add
      (CfgSeries.SupportedOn.finsetSum _ fun a _ => CfgSeries.supportedOn_single ?_ 1)
      (CfgSeries.SupportedOn.finsetSum _ fun a _ => CfgSeries.supportedOn_single ?_ 1)
    · exact CfgSeries.sum_literalCount_wire_left (placementCopy E 3).injective _ _
        (placementCopy_ne E (by decide) a) a
    · exact CfgSeries.sum_literalCount_wire_left (placementCopy E 3).injective _ _
        (placementCopy_ne E (by decide) a) a

/-- **The convolution product, read**: `e^{Δ_Q} ≫ (f ⊗ g) ≫ μ_R` reads, along any placement, as
the product of the readings of `f` and `g`. -/
theorem toSym_expDiagonal_comp_tensorHom_comp_merge {Q R : InterfaceCfg Sym}
    (c : Q.symbols ↪ Sym) (d : R.symbols ↪ Sym) (h : ∀ a b, c a ≠ d b) (f g : Q ⟶ R) :
    toSym (sumElimEmbedding c d h) (expDiagonal Q ≫ (f ⊗ₘ g) ≫ merge R) =
      toSym (sumElimEmbedding c d h) f * toSym (sumElimEmbedding c d h) g := by
  classical
  obtain ⟨EQ, hEQ⟩ := Interface.exists_embedding_avoid (Fin 2 × Q.symbols)
    (Finset.univ.map c ∪ Finset.univ.map d)
  obtain ⟨ER, hER⟩ := Interface.exists_embedding_avoid (Fin 2 × R.symbols)
    (Finset.univ.map c ∪ Finset.univ.map d ∪ Finset.univ.map EQ)
  have hcq : ∀ k a b, c a ≠ placementCopy EQ k b := fun k a b e =>
    hEQ (k, b) (Finset.mem_union_left _ (Finset.mem_map.2 ⟨a, Finset.mem_univ a, e⟩))
  have hdq : ∀ k a b, d a ≠ placementCopy EQ k b := fun k a b e =>
    hEQ (k, b) (Finset.mem_union_right _ (Finset.mem_map.2 ⟨a, Finset.mem_univ a, e⟩))
  have hdr : ∀ k a b, d a ≠ placementCopy ER k b := fun k a b e =>
    hER (k, b) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_map.2 ⟨a, Finset.mem_univ a, e⟩)))
  have hqr : ∀ k k' a b, placementCopy EQ k a ≠ placementCopy ER k' b := fun k k' a b e =>
    hER (k', b) (Finset.mem_union_right _ (Finset.mem_map.2 ⟨(k, a), Finset.mem_univ _, e⟩))
  have hcq0 := hcq 0
  have hcq1 := hcq 1
  have hdq0 := hdq 0
  have hdq1 := hdq 1
  have hdr0 := hdr 0
  have hdr1 := hdr 1
  have hq0r0 := hqr 0 0
  have hq0r1 := hqr 0 1
  have hq1r0 := hqr 1 0
  have hq1r1 := hqr 1 1
  have hq : ∀ a b, placementCopy EQ 0 a ≠ placementCopy EQ 1 b := placementCopy_ne EQ (by decide)
  have hr : ∀ a b, placementCopy ER 0 a ≠ placementCopy ER 1 b := placementCopy_ne ER (by decide)
  rw [toSym_expDiagonal_comp (d₁ := placementCopy EQ 0) (d₂ := placementCopy EQ 1) hq
      (by disjoint_placements) h (by disjoint_placements),
    toSym_comp_merge (d₁ := placementCopy ER 0) (d₂ := placementCopy ER 1) hr
      (by disjoint_placements) (by disjoint_placements) (by disjoint_placements),
    toSym_tensorHom_at hq hr (by disjoint_placements) hq0r0 hq1r1, CfgSeries.relabel_mul,
    CfgSeries.relabel_mul, CfgSeries.relabel_relabel, CfgSeries.relabel_relabel]
  congr 1 <;> refine (toSym_eq_relabel _ (fun x => ?_) _).symm <;> rcases x with a | b <;>
    simp (disch := disjoint_placements) only [sumElimEmbedding_apply, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, extend_apply_placement, extend_apply_of_ne, id_eq]

end InterfaceCfg

namespace KarCfg

variable {Sym : Type u} [Infinite Sym]

/-- `(R, id_R)`, the object of Kar(Cfg) of an interface `R`. -/
noncomputable abbrev ofInterface (R : InterfaceCfg Sym) : KarCfg Sym :=
  (toKaroubi (InterfaceCfg Sym)).obj R

/-- `χ_1` as an endomorphism of `(R, id_R)`. -/
noncomputable def chiOneEnd (R : InterfaceCfg Sym) : ofInterface R ⟶ ofInterface R :=
  (toKaroubi (InterfaceCfg Sym)).map (InterfaceCfg.chiOne R)

/-- **`χ_1 : (R, id_R) → (R, χ_1)`**, the morphism of the cofree comonoid on `(R, χ_1)`. -/
noncomputable def oneLiteralDer (R : InterfaceCfg Sym) : ofInterface R ⟶ oneLiteral R :=
  ⟨InterfaceCfg.chiOne R, (Category.id_comp _).trans (InterfaceCfg.chiOne_comp_chiOne R)⟩

/-- The inclusion `χ_1 : (R, χ_1) → (R, id_R)`. -/
noncomputable def oneLiteralIncl (R : InterfaceCfg Sym) : oneLiteral R ⟶ ofInterface R :=
  ⟨InterfaceCfg.chiOne R, ((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans
    (InterfaceCfg.chiOne_comp_chiOne R)⟩

/-- `(R, χ_1)` is a retract of `(R, id_R)`: the inclusion followed by `χ_1` is the identity. -/
theorem oneLiteralIncl_comp_oneLiteralDer (R : InterfaceCfg Sym) :
    oneLiteralIncl R ≫ oneLiteralDer R = 𝟙 (oneLiteral R) := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f, Karoubi.id_f]
  exact InterfaceCfg.chiOne_comp_chiOne R

/-- `χ_1` followed by the inclusion is `χ_1` on `(R, id_R)`. -/
theorem oneLiteralDer_comp_oneLiteralIncl (R : InterfaceCfg Sym) :
    oneLiteralDer R ≫ oneLiteralIncl R = chiOneEnd R := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f]
  exact InterfaceCfg.chiOne_comp_chiOne R

/-- The inclusion followed by `χ_1` on `(R, id_R)` is the inclusion. -/
theorem oneLiteralIncl_comp_chiOneEnd (R : InterfaceCfg Sym) :
    oneLiteralIncl R ≫ chiOneEnd R = oneLiteralIncl R := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f]
  exact InterfaceCfg.chiOne_comp_chiOne R

/-- **`χ_1` followed by the counit is zero**, in Kar(Cfg). -/
theorem chiOneEnd_comp_counit (R : InterfaceCfg Sym) :
    chiOneEnd R ≫ ε[ofInterface R] = zero _ _ := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f, toKaroubi_counit_f, zero_f]
  exact InterfaceCfg.chiOne_comp_emptyTest R

/-- **The unit followed by `χ_1` is zero**, in Kar(Cfg). -/
theorem one_comp_chiOneEnd (R : InterfaceCfg Sym) : η[ofInterface R] ≫ chiOneEnd R = zero _ _ := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f, toKaroubi_one_f, zero_f]
  exact InterfaceCfg.emptyPoint_comp_chiOne R

/-- **`μ_R` followed by `χ_1`**, in Kar(Cfg), as a sum of two convolution elements. -/
theorem mul_comp_chiOneEnd (R : InterfaceCfg Sym) :
    (⟨μ[ofInterface R] ≫ chiOneEnd R⟩ : Conv (ofInterface R ⊗ ofInterface R) (ofInterface R)) =
      ⟨(chiOneEnd R ⊗ₘ (ε[ofInterface R] ≫ η[ofInterface R])) ≫ μ[ofInterface R]⟩ +
      ⟨((ε[ofInterface R] ≫ η[ofInterface R]) ⊗ₘ chiOneEnd R) ≫ μ[ofInterface R]⟩ := by
  apply Conv.ext
  rw [add_hom]
  apply Karoubi.hom_ext
  rw [sum_f, Karoubi.comp_f, toKaroubi_mul_f]
  refine (InterfaceCfg.merge_comp_chiOne R).trans (congrArg InterfaceCfg.sum (funext fun b => ?_))
  cases b <;> simp only [Bool.cond_true, Bool.cond_false, Karoubi.comp_f, tensorHom_f',
    toKaroubi_mul_f, toKaroubi_counit_f, toKaroubi_one_f] <;> rfl

/-- **`χ_1` followed by `e^{Δ_R}`**, in Kar(Cfg), as a sum of two convolution elements. -/
theorem chiOneEnd_comp_comul (R : InterfaceCfg Sym) :
    (⟨chiOneEnd R ≫ Δ[ofInterface R]⟩ : Conv (ofInterface R) (ofInterface R ⊗ ofInterface R)) =
      ⟨Δ[ofInterface R] ≫ (chiOneEnd R ⊗ₘ (ε[ofInterface R] ≫ η[ofInterface R]))⟩ +
      ⟨Δ[ofInterface R] ≫ ((ε[ofInterface R] ≫ η[ofInterface R]) ⊗ₘ chiOneEnd R)⟩ := by
  apply Conv.ext
  rw [add_hom]
  apply Karoubi.hom_ext
  rw [sum_f, Karoubi.comp_f, toKaroubi_comul_f]
  refine (InterfaceCfg.chiOne_comp_expDiagonal R).trans
    (congrArg InterfaceCfg.sum (funext fun b => ?_))
  cases b <;> simp only [Bool.cond_true, Bool.cond_false, Karoubi.comp_f, tensorHom_f',
    toKaroubi_comul_f, toKaroubi_counit_f, toKaroubi_one_f] <;> rfl

section Reading

variable {Q R : InterfaceCfg Sym} (c : Q.symbols ↪ Sym) (d : R.symbols ↪ Sym)
  (h : ∀ a b, c a ≠ d b)

/-- The reading of a convolution element from `(Q, id_Q)` to `(R, id_R)`, along placements. -/
noncomputable def convRead (x : Conv (ofInterface Q) (ofInterface R)) : CfgSeries Sym :=
  InterfaceCfg.toSym (sumElimEmbedding c d h) x.hom.f

/-- The unit of convolution reads as `1`. -/
theorem convRead_one : convRead c d h 1 = 1 := by
  rw [convRead, Conv.one_hom, Karoubi.comp_f, toKaroubi_counit_f, toKaroubi_one_f]
  exact InterfaceCfg.toSym_emptyTest_comp_emptyPoint Q R c d h

/-- **The convolution product reads as the product of the readings.** -/
theorem convRead_mul (x y : Conv (ofInterface Q) (ofInterface R)) :
    convRead c d h (x * y) = convRead c d h x * convRead c d h y := by
  rw [convRead, mul_hom_eq, Karoubi.comp_f, Karoubi.comp_f, tensorHom_f', toKaroubi_comul_f,
    toKaroubi_mul_f]
  exact InterfaceCfg.toSym_expDiagonal_comp_tensorHom_comp_merge c d h x.hom.f y.hom.f

/-- Convolution powers read as powers of the reading. -/
theorem convRead_pow (x : Conv (ofInterface Q) (ofInterface R)) (n : ℕ) :
    convRead c d h (x ^ n) = convRead c d h x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, convRead_one]
  | succ n ih => rw [pow_succ, pow_succ, convRead_mul, ih]

omit [Infinite Sym] in
/-- The reading of a sum of a family is the sum of the readings. -/
theorem convRead_convSum {ι : Type*} (f : ι → Conv (ofInterface Q) (ofInterface R)) :
    convRead c d h (convSum f) = ∑' i, convRead c d h (f i) := by
  rw [convRead, convSum, sum_f, InterfaceCfg.toSym_sum]
  rfl

omit [Infinite Sym] in
/-- The reading of a multiple is the multiple of the reading. -/
theorem convRead_smul (a : ℝ≥0∞) (x : Conv (ofInterface Q) (ofInterface R)) :
    convRead c d h (a • x) = a • convRead c d h x :=
  InterfaceCfg.toSym_smul _ a x.hom.f

/-- **The convolution exponential reads as the exponential of the reading.** -/
theorem convRead_convExp (x : Conv (ofInterface Q) (ofInterface R)) :
    convRead c d h (convExp x) = CfgSeries.exp (convRead c d h x) := by
  rw [convExp, convRead_convSum, CfgSeries.exp]
  exact tsum_congr fun n => by rw [convRead_smul, convRead_pow]

end Reading

/-- **The identity is the convolution exponential of `χ_1`**: read along placements, both are
`e^{w_R}`. -/
theorem convExp_chiOneEnd (R : InterfaceCfg Sym) :
    (convExp (⟨chiOneEnd R⟩ : Conv (ofInterface R) (ofInterface R))).hom = 𝟙 (ofInterface R) := by
  classical
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 2 × R.symbols) (∅ : Finset Sym)
  have h : ∀ a b, InterfaceCfg.placementCopy E 0 a ≠ InterfaceCfg.placementCopy E 1 b :=
    InterfaceCfg.placementCopy_ne E (by decide)
  apply Karoubi.hom_ext
  apply InterfaceCfg.toSym_injective (sumElimEmbedding _ _ h)
  have e := convRead_convExp _ _ h (⟨chiOneEnd R⟩ : Conv (ofInterface R) (ofInterface R))
  unfold convRead at e
  rw [e, Karoubi.id_f, toKaroubi_obj_p, InterfaceCfg.toSym_id_at]
  exact congrArg CfgSeries.exp (InterfaceCfg.toSym_chiOne R _ _ h)

section Cofree

variable {R : InterfaceCfg Sym} {Φ : KarCfg Sym} [ComonObj Φ]

/-- **`χ_1` after a product**: when `x ≫ χ_1 = x`, `χ_1` after `a * x` is `a ≫ ε ≫ η` times `x`.
-/
theorem chiOne_mul (a x : Conv Φ (ofInterface R)) (hx : x.hom ≫ chiOneEnd R = x.hom) :
    postcompAddHom (chiOneEnd R) (a * x) =
      ⟨a.hom ≫ ε[ofInterface R] ≫ η[ofInterface R]⟩ * x := by
  have h := congrArg (precompAddHom (Δ[Φ] ≫ (a.hom ⊗ₘ x.hom))) (mul_comp_chiOneEnd R)
  rw [map_add] at h
  have hx0 : x.hom ≫ ε[ofInterface R] ≫ η[ofInterface R] = zero _ _ := by
    rw [← hx, Category.assoc, ← Category.assoc (chiOneEnd R), chiOneEnd_comp_counit, zero_comp,
      comp_zero]
  have h1 : precompAddHom (Δ[Φ] ≫ (a.hom ⊗ₘ x.hom))
      ⟨(chiOneEnd R ⊗ₘ (ε[ofInterface R] ≫ η[ofInterface R])) ≫ μ[ofInterface R]⟩ = 0 := by
    apply Conv.ext
    rw [precompAddHom_hom, Category.assoc, tensorHom_comp_tensorHom_assoc, hx0, tensorHom_zero,
      zero_comp, comp_zero]
    rfl
  have h2 : precompAddHom (Δ[Φ] ≫ (a.hom ⊗ₘ x.hom))
      ⟨((ε[ofInterface R] ≫ η[ofInterface R]) ⊗ₘ chiOneEnd R) ≫ μ[ofInterface R]⟩ =
        ⟨a.hom ≫ ε[ofInterface R] ≫ η[ofInterface R]⟩ * x := by
    apply Conv.ext
    rw [precompAddHom_hom, mul_hom_eq, Category.assoc, tensorHom_comp_tensorHom_assoc, hx]
  rw [h1, h2, zero_add] at h
  rw [← h]
  apply Conv.ext
  rw [postcompAddHom_hom, precompAddHom_hom, mul_hom_eq]
  simp only [Category.assoc]

/-- **`χ_1` after a convolution exponential**: when `x ≫ χ_1 = x`, the convolution exponential
of `x` followed by `χ_1` is `x`. -/
theorem convExp_comp_chiOneEnd (x : Conv Φ (ofInterface R)) (hx : x.hom ≫ chiOneEnd R = x.hom) :
    (convExp x).hom ≫ chiOneEnd R = x.hom := by
  have hε : postcomp ε[ofInterface R] x = 0 := by
    apply Conv.ext
    show x.hom ≫ ε[ofInterface R] = zero _ _
    rw [← hx, Category.assoc, chiOneEnd_comp_counit, comp_zero]
  have hP : ∀ n, postcompAddHom (chiOneEnd R) (x ^ n) = if n = 1 then x else 0 := by
    intro n
    rcases n with _ | n
    · apply Conv.ext
      rw [pow_zero, postcompAddHom_hom, Conv.one_hom, Category.assoc, one_comp_chiOneEnd,
        comp_zero]
      rfl
    · rw [pow_succ, chiOne_mul _ _ hx]
      rcases n with _ | n
      · have h1 : (⟨(x ^ 0).hom ≫ ε[ofInterface R] ≫ η[ofInterface R]⟩ : Conv Φ (ofInterface R)) =
            1 := by
          apply Conv.ext
          rw [pow_zero]
          show (ε[Φ] ≫ η[ofInterface R]) ≫ ε[ofInterface R] ≫ η[ofInterface R] =
            ε[Φ] ≫ η[ofInterface R]
          rw [Category.assoc, ← Category.assoc η[ofInterface R], BimonObj.one_counit,
            Category.id_comp]
        rw [h1, one_mul]
        rfl
      · have h0 : (⟨(x ^ (n + 1)).hom ≫ ε[ofInterface R] ≫ η[ofInterface R]⟩ :
            Conv Φ (ofInterface R)) = 0 := by
          have hp := congrArg Conv.hom (map_pow (postcomp ε[ofInterface R]) x (n + 1))
          rw [hε, zero_pow (Nat.succ_ne_zero n)] at hp
          have hp' : (x ^ (n + 1)).hom ≫ ε[ofInterface R] = zero _ _ := hp
          apply Conv.ext
          show (x ^ (n + 1)).hom ≫ ε[ofInterface R] ≫ η[ofInterface R] = zero _ _
          rw [← Category.assoc, hp', zero_comp]
        rw [h0, zero_mul]
        rfl
  have h := postcompAddHom_convSum (chiOneEnd R) fun n : ℕ => (n.factorial : ℝ≥0∞)⁻¹ • x ^ n
  have h2 : (convSum fun n : ℕ =>
      postcompAddHom (chiOneEnd R) ((n.factorial : ℝ≥0∞)⁻¹ • x ^ n)) = x := by
    rw [convSum_eq_single _ 1 fun n hn => by
      rw [postcompAddHom_smul, hP, ite_eq_right_iff.2 fun h => absurd h hn, smul_zero]]
    rw [postcompAddHom_smul, hP, ite_eq_left rfl, Nat.factorial_one, Nat.cast_one, inv_one,
      one_smul]
  exact congrArg Conv.hom (h.trans h2)

/-- **The convolution exponential is a morphism of comonoids**: for `Φ` cocommutative and
`x ≫ χ_1 = x`. -/
theorem convExp_isComonHom [IsCommComonObj Φ] (x : Conv Φ (ofInterface R))
    (hx : x.hom ≫ chiOneEnd R = x.hom) : IsComonHom (convExp x).hom where
  hom_counit := by
    have hε : postcomp ε[ofInterface R] x = 0 := by
      apply Conv.ext
      show x.hom ≫ ε[ofInterface R] = zero _ _
      rw [← hx, Category.assoc, chiOneEnd_comp_counit, comp_zero]
    have h := postcomp_convExp ε[ofInterface R] x
    rw [hε, convExp_zero] at h
    have h' := congrArg Conv.hom h
    exact h'.trans (Category.comp_id _)
  hom_comul := by
    have hd : postcomp Δ[ofInterface R] x =
        postcomp (unitRight (ofInterface R) (ofInterface R)) x +
          postcomp (unitLeft (ofInterface R) (ofInterface R)) x := by
      have h := congrArg (precompAddHom x.hom) (chiOneEnd_comp_comul R)
      rw [map_add] at h
      convert h using 2
      · apply Conv.ext
        show x.hom ≫ Δ[ofInterface R] = x.hom ≫ chiOneEnd R ≫ Δ[ofInterface R]
        rw [← Category.assoc, hx]
      · apply Conv.ext
        show x.hom ≫ unitRight _ _ = x.hom ≫ Δ[ofInterface R] ≫ _
        rw [comul_tensorHom_counit_one, ← Category.assoc, hx]
      · apply Conv.ext
        show x.hom ≫ unitLeft _ _ = x.hom ≫ Δ[ofInterface R] ≫ _
        rw [comul_counit_one_tensorHom, ← Category.assoc, hx]
    have h := postcomp_convExp Δ[ofInterface R] x
    rw [hd, convExp_add (commute _ _), ← postcomp_convExp, ← postcomp_convExp] at h
    exact (congrArg Conv.hom h).trans (unitRight_mul_unitLeft _ _)

/-- **Uniqueness**: a morphism of comonoids `g` into `(R, id_R)` is the convolution exponential
of `g` followed by `χ_1`. -/
theorem eq_convExp_of_isComonHom (g : Φ ⟶ ofInterface R) [IsComonHom g] :
    g = (convExp (⟨g ≫ chiOneEnd R⟩ : Conv Φ (ofInterface R))).hom := by
  have e := congrArg Conv.hom
    (precomp_convExp g (⟨chiOneEnd R⟩ : Conv (ofInterface R) (ofInterface R)))
  calc g = g ≫ (convExp (⟨chiOneEnd R⟩ : Conv (ofInterface R) (ofInterface R))).hom := by
        rw [convExp_chiOneEnd, Category.comp_id]
    _ = _ := e

end Cofree

/-- **Theorem 8.7(1) at `(R, χ_1)`**: `(R, id_R)`, with the comonoid `(R, [ ], e^{Δ_R})` and
`χ_1 : (R, id_R) → (R, χ_1)`, is a cofree commutative comonoid on `(R, χ_1)`; the cofree
extension of `f` is the convolution exponential of `f` followed by the inclusion. -/
noncomputable def cofreeOneLiteral (R : InterfaceCfg Sym) : CofreeCommComon (oneLiteral R) where
  X := ofInterface R
  der := oneLiteralDer R
  lift f := (convExp (⟨f ≫ oneLiteralIncl R⟩ : Conv _ (ofInterface R))).hom
  isComonHom_lift f :=
    convExp_isComonHom _ (by
      show (f ≫ oneLiteralIncl R) ≫ chiOneEnd R = f ≫ oneLiteralIncl R
      rw [Category.assoc, oneLiteralIncl_comp_chiOneEnd])
  lift_der f := by
    have e : (convExp (⟨f ≫ oneLiteralIncl R⟩ : Conv _ (ofInterface R))).hom ≫ chiOneEnd R =
        f ≫ oneLiteralIncl R :=
      convExp_comp_chiOneEnd _ (by
        show (f ≫ oneLiteralIncl R) ≫ chiOneEnd R = f ≫ oneLiteralIncl R
        rw [Category.assoc, oneLiteralIncl_comp_chiOneEnd])
    rw [← oneLiteralDer_comp_oneLiteralIncl, ← Category.assoc] at e
    calc _ = ((convExp (⟨f ≫ oneLiteralIncl R⟩ : Conv _ (ofInterface R))).hom ≫
          oneLiteralDer R) ≫ oneLiteralIncl R ≫ oneLiteralDer R := by
          rw [oneLiteralIncl_comp_oneLiteralDer, Category.comp_id]
      _ = f := by
          rw [← Category.assoc, e, Category.assoc, oneLiteralIncl_comp_oneLiteralDer,
            Category.comp_id]
  eq_lift f g _ hg := by
    rw [eq_convExp_of_isComonHom g, ← oneLiteralDer_comp_oneLiteralIncl, ← Category.assoc, hg]

/-- **The formula of Theorem 8.7(1) for the cofree extension**, with `μ_R^{(n)}` the iterated
multiplication of `(R, id_R)`: the cofree extension of `f : Φ → (R, χ_1)` is
`Σ_n μ_R^{(n)} ∘ f^{⊗n} ∘ δ^{(n)} / n!`, with `f` followed by the inclusion of `(R, χ_1)`. -/
theorem cofreeOneLiteral_lift_eq_sum (R : InterfaceCfg Sym) {Φ : KarCfg Sym} [ComonObj Φ]
    [IsCommComonObj Φ] (f : Φ ⟶ oneLiteral R) :
    (cofreeOneLiteral R).lift f = sum fun n : ℕ => smul ((n.factorial : ℝ≥0∞)⁻¹)
      (Comonoids.comulPow Φ n ≫ Comonoids.tensorPowMap (f ≫ oneLiteralIncl R) n ≫
        mulPow (ofInterface R) n) := by
  show (convSum _).hom = _
  exact congrArg sum (funext fun n => by rw [smul_hom, pow_hom])

/-- **The convolution exponential between interfaces is the exponential**: for
`x : (Q, id_Q) → (R, id_R)`, the convolution exponential of `x` is `e^x`, with `x` read as a
morphism of `Prog`. -/
theorem convExp_hom_f {Q R : InterfaceCfg Sym} (x : Conv (ofInterface Q) (ofInterface R)) :
    (convExp x).hom.f = InterfaceCfg.exponential (InterfaceCfg.homEquivProg Q R x.hom.f) := by
  classical
  obtain ⟨c, -⟩ := Interface.exists_embedding_avoid Q.symbols (∅ : Finset Sym)
  obtain ⟨d, hd⟩ := Interface.exists_embedding_avoid R.symbols (Finset.univ.map c)
  have h : ∀ a b, c a ≠ d b := fun a b e =>
    hd b (Finset.mem_map.2 ⟨a, Finset.mem_univ a, e⟩)
  apply InterfaceCfg.toSym_injective (sumElimEmbedding c d h)
  have e := convRead_convExp c d h x
  unfold convRead at e
  refine e.trans ((congrArg CfgSeries.exp ?_).trans (InterfaceCfg.toSym_exponential _ _).symm)
  exact (CfgSeries.ofSeries_toSeries _).symm

/-- **The cofree extension is the exponential** (Theorem 8.7(1), for `Φ = (Q, id_Q)`): the
cofree extension of `f : (Q, id_Q) → (R, χ_1)` is `e^f`, the exponential of `f` read as a
morphism of `Prog`. -/
theorem cofreeOneLiteral_lift_f {Q R : InterfaceCfg Sym} (f : ofInterface Q ⟶ oneLiteral R) :
    ((cofreeOneLiteral R).lift f).f =
      InterfaceCfg.exponential (InterfaceCfg.homEquivProg Q R f.f) :=
  (convExp_hom_f _).trans
    (congrArg (fun t => InterfaceCfg.exponential (InterfaceCfg.homEquivProg Q R t))
      (Karoubi.comp_p f))

/-- **Every morphism of comonoids between interfaces is an exponential**: a morphism of comonoids
`g : (Q, id_Q) → (R, id_R)` is `e^h` for `h := g ≫ χ_1`, read as a morphism of `Prog`. -/
theorem eq_exponential_of_isComonHom {Q R : InterfaceCfg Sym} (g : ofInterface Q ⟶ ofInterface R)
    [IsComonHom g] :
    g.f = InterfaceCfg.exponential
      (InterfaceCfg.homEquivProg Q R (g.f ≫ InterfaceCfg.chiOne R)) :=
  (congrArg Karoubi.Hom.f (eq_convExp_of_isComonHom g)).trans (convExp_hom_f _)

/-- **The exponential of a morphism into `(R, χ_1)` is a morphism of comonoids**: for
`h : Q → R` with `h ≫ χ_1 = h`, `e^h` from `(Q, id_Q)` to `(R, id_R)`. -/
theorem isComonHom_exponential {Q R : InterfaceCfg Sym} (h : Q ⟶ R)
    (hh : h ≫ InterfaceCfg.chiOne R = h) :
    IsComonHom ((toKaroubi (InterfaceCfg Sym)).map
      (InterfaceCfg.exponential (InterfaceCfg.homEquivProg Q R h)) :
        ofInterface Q ⟶ ofInterface R) := by
  have e : (convExp (⟨(toKaroubi (InterfaceCfg Sym)).map h⟩ :
      Conv (ofInterface Q) (ofInterface R))).hom = (toKaroubi (InterfaceCfg Sym)).map
        (InterfaceCfg.exponential (InterfaceCfg.homEquivProg Q R h)) :=
    Karoubi.hom_ext _ _ (convExp_hom_f _)
  rw [← e]
  exact convExp_isComonHom _ (Karoubi.hom_ext _ _ hh)

end KarCfg

end Contraction.AtOne
