import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.TensorPlacements
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.WiresAlong
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Karoubi

/-!
# The part `χ_1` of the identity, and the object `(R, χ_1)`

Paper III (Logic) at main c21fa109, Section 8.2, the paragraph before Theorem 8.7 (LOG-132),
`s8-configurations.tex`, sets `χ_n := w_R^n / n!`, the part of `id_R` with `n` wires, and states
that composing with `χ_n` keeps the configurations with exactly `n` literals on `R`, so that `χ_1`
is an idempotent. This module proves this for `n = 1` and every interface `R`, and defines the
object `(R, χ_1)` of Kar(Cfg) of Theorem 8.7(1); `Cfg/Splitting.lean` proves it on series for every
`n` and an interface with one symbol. The paper's description of the morphisms into `(R, χ_1)`, as
those with exactly one literal on `R` in each configuration, is not proved here.

* **One sign at each symbol** (`expectCount_of_oneSignOn`): when the literals of a configuration
  have one sign at each symbol of `A`, its count on `A` is the configuration, once, when it has no
  literal on `A`, and nothing otherwise; this extends `expectCount_of_oneSign` of
  `Cfg/LiteralFree.lean`, which asks for one sign at every symbol. With
  `Configuration.literalCount_eq_zero_iff`, a configuration has no literal at `x` exactly when none
  of its heads has the symbol `x`.
* **The part with `n` literals** (`CfgSeries.literalCountPartOn`): the configurations of a series
  with exactly `n` literals at the symbols `m a` together; a series supported there is its part
  (`CfgSeries.literalCountPartOn_of_supportedOn`).
* **Executing beside the wires `m a → y a`** (`CfgSeries.expect_single_mul_sum_wire`,
  `CfgSeries.expect_mul_sum_wire`): executing the symbols `m a` keeps the part with exactly one
  literal at those symbols, relabelled to the `y a`, when the literals there have the signs of the
  wires; the case of one configuration uses the power test `n = 1` of `Cfg/Splitting.lean` symbol by
  symbol.
* **`χ_1`** (`InterfaceCfg.chiOne`): the identity of `R` in `Prog`, as a morphism of `Cfg`; read
  along placements, the sum of the wires of `R` (`InterfaceCfg.toSym_chiOne`). Composing with it,
  last or first, keeps the part with exactly one literal on `R`, relabelled
  (`InterfaceCfg.toSym_comp_chiOne`, `InterfaceCfg.toSym_chiOne_comp`), so it is an idempotent
  (`InterfaceCfg.chiOne_comp_chiOne`).
* **`(R, χ_1)`** (`KarCfg.oneLiteral`): the object of Kar(Cfg).

Package declarations used: `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`CfgSeries.expect`, `CfgSeries.expect_expect`, `CfgSeries.expect_single`, `CfgSeries.expect_smul`,
`CfgSeries.expect_tsum`, `CfgSeries.expect_zero`, `CfgSeries.ofCount_single`,
`Configuration.heads_ofFamily`, `expectCount` (from `Lists/AtOne/Cfg/Expectation.lean`);
`InterfaceCfg`, `InterfaceCfg.homEquivProg`, `InterfaceCfg.toSym`, `InterfaceCfg.toSym_injective`,
`InterfaceProg.of` (from `Lists/AtOne/Cfg/Interfaces.lean`); `KarCfg` (from
`Lists/AtOne/Cfg/Karoubi.lean`); `expectCount_of_free` (from `Lists/AtOne/Cfg/LiteralFree.lean`);
`InterfaceCfg.toSym_comp_at` (from `Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`,
`CfgSeries.SupportedOn`, `CfgSeries.ext`, `CfgSeries.ofSeries`, `CfgSeries.pushforward_single`,
`CfgSeries.pushforward_smul`, `CfgSeries.pushforward_tsum`, `CfgSeries.single`,
`CfgSeries.smul_mul'`, `CfgSeries.supportedOn_single`, `CfgSeries.tsum_mul`, `CfgSeries.tsum_single`
(from `Lists/AtOne/Cfg/Product.lean`); `CfgSeries.relabel` (from
`Lists/AtOne/Cfg/Relabelling.lean`); `CfgSeries.expect_single_mul_single_pow_wire`,
`CfgSeries.expect_sum`, `CfgWires.wireConfiguration_flip` (from `Lists/AtOne/Cfg/Splitting.lean`);
`InterfaceCfg.extend_apply_of_ne`, `InterfaceCfg.extend_apply_placement`,
`InterfaceCfg.placementCopy`, `InterfaceCfg.placementCopy_ne` (from
`Lists/AtOne/Cfg/TensorPlacements.lean`); `CfgSeries.SupportedOn.finsetSum`,
`CfgSeries.relabel_finsetSum`, `CfgSeries.relabel_single_wire` (from
`Lists/AtOne/Cfg/WireFans.lean`); `CfgWires.wireConfiguration`,
`Configuration.literalCount_wireConfiguration` (from `Lists/AtOne/Cfg/Wires.lean`);
`CalculusProg.toSym_wiresAlong`, `CfgSeries.ofSeries_sum_wireSeries`,
`InterfaceCfg.sign_of_mem_heads` (from `Lists/AtOne/Cfg/WiresAlong.lean`);
`Interface.exists_embedding_avoid`, the field `Interface.sign`, the field `Interface.symbols`,
`Interface.toProg`, `InterfaceProg.toSym` (from `Lists/AtOne/Prog/Interfaces.lean`);
`Configuration.heads_relabel`, `Configuration.relabel`, `Configuration.relabel_congr` (from
`Lists/AtOne/Relabelling.lean`); `Configuration.free_iff_heads`, `Configuration.heads`,
`Configuration.heads_mk`, `Configuration.literalCount`, `Configuration.literalCount_mk`, `countAt`,
`literalAt_eq_true` (from `Lists/AtOne/Series.lean`); `Configuration.Free`,
`Configuration.free_ofFamily` (from `Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration`,
`Configuration.ind` (from `Lists/ConfigurationAlgebra/Configuration.lean`); `IsMatching.isPair`,
`Item.head`, `mem_support` (from `Lists/ConfigurationAlgebra/Matching.lean`);
`Configuration.family`, `Configuration.ofFamily_family`, `Configuration.size`,
`mem_solvableMatchings` (from `Lists/ConfigurationAlgebra/Operator.lean`).

Core declarations used: `Item.literal`, `Item.term`, the field `Literal.sign`, `Sign`, `Sign.flip`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax

universe u

variable {S : Type u}

/-- A configuration has no literal at `x` exactly when none of its heads has the symbol `x`. -/
theorem Configuration.literalCount_eq_zero_iff [DecidableEq S] (x : S) (K : Configuration S) :
    K.literalCount x = 0 ↔ ∀ s, (s, x) ∉ K.heads := by
  induction K using Configuration.ind with
  | h L =>
    rw [Configuration.literalCount_mk, Configuration.heads_mk, countAt, List.countP_eq_zero]
    constructor
    · rintro h s ⟨y, hy, hp⟩
      cases y with
      | term t => cases hp
      | literal l =>
        simp only [Item.head, Option.some.injEq, Prod.mk.injEq] at hp
        exact h _ hy (by simp [hp.2])
    · rintro h y hy hl
      obtain ⟨l, rfl, hsym⟩ := literalAt_eq_true.1 hl
      exact h l.sign ⟨_, hy, by rw [← hsym]; rfl⟩

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification GroundSemantics CategoryTheory MonoidalCategory
open Contraction.Logic
open Function (Embedding)
open scoped ENNReal

universe u

variable {S : Type u}

open Classical in
/-- **No complementary literals on `A`**: when the literals of a configuration have one sign at
each symbol of `A`, no matching on `A` has a pair, so the count on `A` is the configuration, once,
when it has no literal on `A`, and nothing otherwise. -/
theorem expectCount_of_oneSignOn {A : Set S} {C : Configuration S}
    (h : ∀ f ∈ A, ∀ s s', (s, f) ∈ C.heads → (s', f) ∈ C.heads → s = s') :
    expectCount A C = if C.Free A then Finsupp.single C 1 else 0 := by
  classical
  split_ifs with hC
  · exact expectCount_of_free hC
  · rw [expectCount]
    refine Finset.sum_eq_zero fun M hM => absurd ?_ hC
    obtain ⟨hM, hcl⟩ := Finset.mem_filter.1 hM
    have hheads : ∀ {i : Fin C.size} {p : Sign × S}, Item.head (C.family i) = some p →
        p ∈ C.heads := fun {i} {p} hi => by
      rw [← Configuration.ofFamily_family C, Configuration.heads_ofFamily]
      exact ⟨i, hi⟩
    have hM0 : M = ∅ := Finset.eq_empty_of_forall_notMem fun P hP => by
      obtain ⟨f, hf, h₁, h₂⟩ := (mem_solvableMatchings.1 hM).1.isPair P hP
      exact absurd (h f hf _ _ (hheads h₁) (hheads h₂)) (by decide)
    rw [← Configuration.ofFamily_family C, Configuration.free_ofFamily]
    intro i hi
    obtain ⟨P, hP, -⟩ := mem_support.1 (hcl i hi)
    rw [hM0] at hP
    simp at hP

namespace CfgSeries

/-- **The part with `n` literals on the symbols `m a`**: the configurations of a series with
exactly `n` literals at the symbols `m a` together, with their weights. -/
noncomputable def literalCountPartOn [DecidableEq S] {α : Type*} [Fintype α] (m : α → S)
    (n : ℕ) (σ : CfgSeries S) : CfgSeries S :=
  fun K => if ∑ a, K.literalCount (m a) = n then σ K else 0

/-- A series whose configurations all have `n` literals at the symbols `m a` is its part with
`n` literals there. -/
theorem literalCountPartOn_of_supportedOn [DecidableEq S] {α : Type*} [Fintype α] {m : α → S}
    {n : ℕ} {σ : CfgSeries S} (h : σ.SupportedOn fun K => ∑ a, K.literalCount (m a) = n) :
    literalCountPartOn m n σ = σ := by
  refine ext fun K => ?_
  unfold literalCountPartOn
  split_ifs with hK
  · rfl
  · by_contra hne
    exact hK (h K (Ne.symm hne))

/-- **Composing with `χ_1`, one configuration at a time**: executing the symbols `m a`, on a
configuration whose literals at each `m a` have the sign `sg a`, beside the wires from each `m a`
to `y a`, gives the configuration with `m a` relabelled to `y a` when it has exactly one literal
at the symbols `m a` together, and `0` otherwise. -/
theorem expect_single_mul_sum_wire [DecidableEq S] {α : Type*} [Fintype α] (sg : α → Sign)
    (m y : α → S) (hm : Function.Injective m) (hy : ∀ a b, y a ≠ m b) (K : Configuration S)
    (hK : ∀ s a, (s, m a) ∈ K.heads → s = sg a) :
    expect (Set.range m)
        (single K 1 * ∑ a, single (CfgWires.wireConfiguration (sg a) (m a) (y a)) 1) =
      if ∑ a, K.literalCount (m a) = 1 then single (K.relabel (Function.extend m y id)) 1
      else 0 := by
  classical
  have hupd : ∀ a b x, Function.update id (m a) (y a) x = m b ↔ x = m b ∧ b ≠ a := by
    intro a b x
    by_cases hx : x = m a
    · subst hx
      rw [Function.update_self]
      exact ⟨fun h => absurd h (hy a b), fun h => absurd (hm h.1).symm h.2⟩
    · rw [Function.update_of_ne hx, id]
      exact ⟨fun h => ⟨h, fun hb => hx (hb ▸ h)⟩, fun h => h.1⟩
  have hterm : ∀ a, expect (Set.range m)
      (single K 1 * single (CfgWires.wireConfiguration (sg a) (m a) (y a)) 1) =
      if K.literalCount (m a) = 1 ∧ ∀ b, b ≠ a → K.literalCount (m b) = 0 then
        single (K.relabel (Function.update id (m a) (y a))) 1 else 0 := by
    intro a
    have hrange : Set.range m = {m a} ∪ Set.range m :=
      (Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.2 (Set.mem_range_self a))).symm
    rw [hrange, ← expect_expect, ← pow_one (CfgWires.wireConfiguration (sg a) (m a) (y a)),
      expect_single_mul_single_pow_wire (hy a a) (sg a) K (fun s' hs' => hK s' a hs') 1]
    by_cases h1 : K.literalCount (m a) = 1
    · rw [ite_eq_left h1, Nat.factorial_one, Nat.cast_one, one_smul, expect_single, one_smul]
      have hheads : ∀ s b, (s, m b) ∈ (K.relabel (Function.update id (m a) (y a))).heads ↔
          (s, m b) ∈ K.heads ∧ b ≠ a := by
        intro s b
        rw [Configuration.heads_relabel]
        constructor
        · rintro ⟨p, hp, hq⟩
          simp only [Prod.mk.injEq] at hq
          obtain ⟨rfl, hq⟩ := hq
          obtain ⟨hpb, hba⟩ := (hupd a b p.2).1 hq
          refine ⟨?_, hba⟩
          rw [← hpb]
          exact hp
        · rintro ⟨hp, hba⟩
          refine ⟨(s, m b), hp, ?_⟩
          exact Prod.ext rfl ((hupd a b (m b)).2 ⟨rfl, hba⟩)
      rw [expectCount_of_oneSignOn ?_]
      · by_cases hfree : (K.relabel (Function.update id (m a) (y a))).Free (Set.range m)
        · have hrest : ∀ b, b ≠ a → K.literalCount (m b) = 0 := fun b hba =>
            (Configuration.literalCount_eq_zero_iff _ _).2 fun s hs =>
              Configuration.free_iff_heads.1 hfree _ ((hheads s b).2 ⟨hs, hba⟩) ⟨b, rfl⟩
          rw [ite_eq_left hfree, ite_eq_left ⟨h1, hrest⟩, ofCount_single, Nat.cast_one]
        · rw [ite_eq_right hfree, map_zero, ite_eq_right]
          rintro ⟨-, hrest⟩
          refine hfree (Configuration.free_iff_heads.2 fun p hp ⟨b, hb⟩ => ?_)
          have hp' : (p.1, m b) ∈ (K.relabel (Function.update id (m a) (y a))).heads := by
            rw [hb]
            exact hp
          obtain ⟨hpK, hba⟩ := (hheads p.1 b).1 hp'
          exact (Configuration.literalCount_eq_zero_iff _ _).1 (hrest b hba) p.1 hpK
      · rintro f ⟨b, rfl⟩ s s' hs hs'
        rw [hK s b ((hheads s b).1 hs).1, hK s' b ((hheads s' b).1 hs').1]
    · rw [ite_eq_right h1, zero_smul, expect_zero, ite_eq_right fun h => h1 h.1]
  rw [Finset.mul_sum, expect_sum, Finset.sum_congr rfl fun a _ => hterm a]
  by_cases hsum : ∑ b, K.literalCount (m b) = 1
  · obtain ⟨a₀, -, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun b => K.literalCount (m b)) (by rw [hsum]; exact one_ne_zero)
    have hle : K.literalCount (m a₀) ≤ 1 :=
      hsum ▸ Finset.single_le_sum (f := fun b => K.literalCount (m b))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a₀)
    have h1 : K.literalCount (m a₀) = 1 := by omega
    have hrest : ∀ b, b ≠ a₀ → K.literalCount (m b) = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun b => K.literalCount (m b))
        (Finset.mem_univ a₀)
      rw [hsum, h1] at hadd
      have h0 : ∑ x ∈ Finset.univ.erase a₀, K.literalCount (m x) = 0 := by omega
      exact fun b hb => (Finset.sum_eq_zero_iff.1 h0) b (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
    rw [ite_eq_left hsum, Finset.sum_eq_single a₀
      (fun b _ hb => ite_eq_right fun h => absurd h.1 (by rw [hrest b hb]; exact zero_ne_one))
      (fun h => absurd (Finset.mem_univ a₀) h), ite_eq_left ⟨h1, hrest⟩]
    congr 1
    refine Configuration.relabel_congr fun p hp => ?_
    by_cases hpa : p.2 = m a₀
    · rw [hpa, Function.update_self, hm.extend_apply]
    · rw [Function.update_of_ne hpa]
      by_cases hpm : ∃ b, m b = p.2
      · obtain ⟨b, hb⟩ := hpm
        have hba : b ≠ a₀ := fun h => hpa (h ▸ hb.symm)
        refine absurd ?_ ((Configuration.literalCount_eq_zero_iff _ _).1 (hrest b hba) p.1)
        rw [hb]
        exact hp
      · rw [Function.extend_apply' _ _ _ hpm]
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hsum ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), h.1,
      Finset.sum_eq_zero fun b hb => h.2 b (Finset.ne_of_mem_erase hb)]
    exact Nat.add_zero 1

/-- **Composing with `χ_1` keeps the part with one literal** (Paper III, Section 8): executing
the symbols `m a`, on a series whose literals at each `m a` have the sign `sg a`, beside the
wires from each `m a` to `y a`, keeps the configurations with exactly one literal at the symbols
`m a` together, relabelled to the `y a`. -/
theorem expect_mul_sum_wire [DecidableEq S] {α : Type*} [Fintype α] (sg : α → Sign)
    (m y : α → S) (hm : Function.Injective m) (hy : ∀ a b, y a ≠ m b) (σ : CfgSeries S)
    (hσ : ∀ K, σ K ≠ 0 → ∀ s a, (s, m a) ∈ K.heads → s = sg a) :
    expect (Set.range m) (σ * ∑ a, single (CfgWires.wireConfiguration (sg a) (m a) (y a)) 1) =
      relabel (Function.extend m y id) (literalCountPartOn m 1 σ) := by
  conv_lhs => rw [← tsum_single σ]
  conv_rhs => rw [← tsum_single (literalCountPartOn m 1 σ)]
  rw [tsum_mul, expect_tsum]
  unfold relabel
  rw [pushforward_tsum]
  refine tsum_congr fun K => ?_
  rw [smul_mul', expect_smul, pushforward_smul, pushforward_single]
  by_cases hK : σ K = 0
  · simp [literalCountPartOn, hK]
  · rw [expect_single_mul_sum_wire sg m y hm hy K (hσ K hK)]
    simp only [literalCountPartOn]
    split_ifs <;> simp

end CfgSeries

namespace InterfaceCfg

variable {Sym : Type u}

/-- **`χ_1`, the part of the identity of `R` with one wire** (Paper III, Section 8): the wires
`w_R` of `id_R = e^{w_R}`, without the exponential; the morphism of `Cfg` that is the identity
of `R` in `Prog`. -/
noncomputable def chiOne (R : InterfaceCfg Sym) : R ⟶ R :=
  (homEquivProg R R).symm (𝟙 (InterfaceProg.of R))

/-- `χ_1`, read along placements: the wires `w_R`, one configuration for each symbol. -/
theorem toSym_chiOne (R : InterfaceCfg Sym) (iR iS : R.symbols ↪ Sym)
    (h : ∀ a b, iR a ≠ iS b) :
    toSym (sumElimEmbedding iR iS h) (chiOne R) =
      ∑ a, CfgSeries.single (CfgWires.wireConfiguration (R.sign a) (iR a) (iS a)) 1 := by
  have e : toSym (sumElimEmbedding iR iS h) (chiOne R) = CfgSeries.ofSeries
      (InterfaceProg.toSym (sumElimEmbedding iR iS h) (homEquivProg R R (chiOne R))) := rfl
  rw [e, chiOne, Equiv.apply_symm_apply]
  exact (congrArg CfgSeries.ofSeries (CalculusProg.toSym_wiresAlong
    (R := Interface.toProg R) (S := Interface.toProg R) _ id fun _ => rfl)).trans
      (CfgSeries.ofSeries_sum_wireSeries _ _ _ _)

/-- **Composing with `χ_1` last keeps the part with one literal on `R`**: read along placements,
`f ≫ χ_1` is the part of `f` whose configurations have exactly one literal on `R`. -/
theorem toSym_comp_chiOne [DecidableEq Sym] {X R : InterfaceCfg Sym} (j : X.symbols ↪ Sym)
    (m c : R.symbols ↪ Sym) (hjm : ∀ a b, j a ≠ m b) (hjc : ∀ a b, j a ≠ c b)
    (hmc : ∀ a b, m a ≠ c b) (f : X ⟶ R) :
    toSym (sumElimEmbedding j c hjc) (f ≫ chiOne R) =
      CfgSeries.relabel (Function.extend m c id)
        (CfgSeries.literalCountPartOn m 1 (toSym (sumElimEmbedding j m hjm) f)) := by
  rw [toSym_comp_at j m c hjm hjc hmc, toSym_chiOne]
  exact CfgSeries.expect_mul_sum_wire R.sign m c m.injective (fun a b h => hmc b a h.symm) _
    fun K hK s a hs => by
      have := sign_of_mem_heads (sumElimEmbedding j m hjm) f hK (x := Sum.inr a) hs
      exact this

/-- **Composing with `χ_1` first keeps the part with one literal on `R`**: read along placements,
`χ_1 ≫ g` is the part of `g` whose configurations have exactly one literal on `R`. -/
theorem toSym_chiOne_comp [DecidableEq Sym] {R Y : InterfaceCfg Sym} (c m : R.symbols ↪ Sym)
    (k : Y.symbols ↪ Sym) (hcm : ∀ a b, c a ≠ m b) (hck : ∀ a b, c a ≠ k b)
    (hmk : ∀ a b, m a ≠ k b) (g : R ⟶ Y) :
    toSym (sumElimEmbedding c k hck) (chiOne R ≫ g) =
      CfgSeries.relabel (Function.extend m c id)
        (CfgSeries.literalCountPartOn m 1 (toSym (sumElimEmbedding m k hmk) g)) := by
  rw [toSym_comp_at c m k hcm hck hmk, toSym_chiOne, mul_comm]
  simp only [← CfgWires.wireConfiguration_flip (R.sign _)]
  exact CfgSeries.expect_mul_sum_wire (fun a => (R.sign a).flip) m c m.injective hcm _
    fun K hK s a hs => by
      have := sign_of_mem_heads (sumElimEmbedding m k hmk) g hK (x := Sum.inl a) hs
      exact this

/-- **`χ_1` is an idempotent** (Paper III, Section 8): its configurations have one literal on
`R` each. -/
theorem chiOne_comp_chiOne [Infinite Sym] (R : InterfaceCfg Sym) :
    chiOne R ≫ chiOne R = chiOne R := by
  classical
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 3 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding (placementCopy E 0) (placementCopy E 2)
    (by disjoint_placements))
  rw [toSym_comp_chiOne (placementCopy E 0) (placementCopy E 1) (placementCopy E 2)
      (by disjoint_placements) _ (by disjoint_placements), toSym_chiOne, toSym_chiOne,
    CfgSeries.literalCountPartOn_of_supportedOn ?_, CfgSeries.relabel_finsetSum]
  · simp (disch := disjoint_placements) only [CfgSeries.relabel_single_wire,
      extend_apply_placement, extend_apply_of_ne, id_eq]
  · refine CfgSeries.SupportedOn.finsetSum _ fun a _ => CfgSeries.supportedOn_single ?_ 1
    simp only [Configuration.literalCount_wireConfiguration]
    rw [Finset.sum_add_distrib, Finset.sum_eq_zero fun b _ =>
      ite_eq_right (placementCopy_ne E (by decide) a b)]
    simp only [(placementCopy E 1).injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zero_add]

end InterfaceCfg

namespace KarCfg

variable {Sym : Type u} [Infinite Sym]

/-- **`(R, χ_1)`** (Paper III, Section 8): the interface `R` with the idempotent `χ_1`. Composing
with `χ_1` keeps the configurations with exactly one literal on `R`
(`InterfaceCfg.toSym_comp_chiOne`). -/
noncomputable def oneLiteral (R : InterfaceCfg Sym) : KarCfg Sym :=
  ⟨R, InterfaceCfg.chiOne R, InterfaceCfg.chiOne_comp_chiOne R⟩

end KarCfg

end Contraction.AtOne
