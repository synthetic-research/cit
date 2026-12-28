import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.PackingMorphisms

/-!
# The decoder, the symmetriser and the packing of the empty interface

Paper III (Logic) at main 58454a2a: the decoder, the symmetriser and the packing of
Definition 7.9 (LOG-095), and Lemma 7.10 (LOG-096) (1), (2) and (3), for `R = ∅`, the interface
`{b}` with the sign `+` (`InterfaceCfg.positive b`) and the interfaces `S` without `b`. With no
symbol in `R`, there is one size list, the empty one, whose group `G_()` has order `1`, and the
code is `c_()(t) = lst() = nil`. So `dec(∅) = [b⁻(nil)]`, `symm(∅) = [b⁻(nil), b'⁺(nil)]` and
`pk_∅(E) = [E, b⁺(nil)]`, with `nil` the symbol of the empty list. In diagrammatic order
`f ≫ g` is the paper's `g ∘ f`.

* **Series.** The packing `pk_∅(σ) = ∑_E σ(E) [E, b⁺(nil)]` (`CfgCodes.packEmptySeries`). Each
  of (1) and (2) is a capping with one cap (Lemma 5.42, LOG-057), whose one equation `t ≐ nil`
  is between the two literals on `b`, whatever the other items of the cap
  (`CfgCodes.solvable_capping₁_congr`): `(pk_∅(σ) + [b⁻(nil)])_{b} = σ`
  (`CfgCodes.execution_packEmptySeries_add_decEmpty`) and
  `pk_∅((τ + [b⁻(nil)])_{b}) = (τ + [b⁻(nil), b'⁺(nil)])_{b}`
  (`CfgCodes.packEmptySeries_execution_decEmpty`). With `symm(∅) = pk_∅(dec(∅))`
  (`CfgCodes.packEmptySeries_decEmpty`), they give the series of the first sentence of (3)
  (`CfgCodes.execution_symmEmpty_add_decEmpty`, `CfgCodes.execution_symmEmpty_add_symmEmpty`).
* **Morphisms.** The decoder `dec(∅) : {b} → ∅` and the symmetriser `symm(∅) : {b} → {b}` of
  `Prog` (`CfgCodes.decEmptyProg`, `CfgCodes.symmEmptyProg`) are the morphisms `adec(∅)` and
  `symm(∅)` of `Cfg` (`CfgCodes.adecEmpty`, `CfgCodes.symmEmpty`, in
  `Lists/AtOne/Cfg/Encoders.lean`), as `Cfg(R, S) := Prog(R, S)`; they are read along any
  placement (`CfgCodes.toSym_decEmptyProg_at`, `CfgCodes.toSym_symmEmptyProg_at`). The packing
  `pk_∅(f) : S → {b}` of `f : S → ∅` (`CfgCodes.packEmptyProg`, `CfgCodes.toSym_packEmptyProg`)
  has one output (`CfgCodes.oneOutput_packEmptyProg`), so lies in `Kc(S, {b})`.
* **Lemma 7.10 for `R = ∅`.** (1) `dec(∅) ∘ pk_∅(f) = f`
  (`CfgCodes.packEmptyProg_comp_decEmptyProg`); (2) `pk_∅(dec(∅) ∘ h) = symm(∅) ∘ h` for
  `h ∈ Kc(S, {b})` (`CfgCodes.packEmptyProg_comp_eq_comp_symmEmptyProg`); (3)
  `symm(∅) ∘ symm(∅) = symm(∅)`, `dec(∅) ∘ symm(∅) = dec(∅)`
  (`CfgCodes.symmEmptyProg_comp_symmEmptyProg`, `CfgCodes.symmEmptyProg_comp_decEmptyProg`), and
  the bijection `h ↦ dec(∅) ∘ h` from the `h ∈ Kc(S, {b})` with `symm(∅) ∘ h = h` onto
  `Prog(S, ∅)`, with the inverse `pk_∅` (`CfgCodes.packEmptyEquiv`,
  `CfgCodes.packEmptyEquiv_apply`, `CfgCodes.packEmptyEquiv_symm_apply`). As for one symbol, the
  composites of (2) and (3) are read with the middle interface `{b}` on a fresh copy of `b`, so
  `Sym` is infinite there; `dec(∅) ∘ symm(∅) = dec(∅)` needs only two symbols, and (1) neither.

Not here: Lemma 7.10 (4), which needs `Kc` closed under composition (Lemma 7.7 (1)); the
interfaces `R` with two or more symbols; and the interfaces `S` with `b`.

Package declarations used: `Logic.Prog.homSign`, `Logic.Prog.ports` (from
`ExecutionRules/Category.lean`); `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`Programme.series_of_unique`, `capLiteral`, `cappedClause`, `mem_heads_of_mem_out`,
`mk_map_rename_of_injective`, `not_mem_offList`, `offList` (from `Lists/AtOne/Cappings.lean`);
`CalculusCfg` (from `Lists/AtOne/Cfg/Category.lean`); `CfgCodes.mk_mul_mk_of_vars_eq_nil` (from
`Lists/AtOne/Cfg/Codes.lean`); `CfgCodes.adecEmpty`, `CfgCodes.copyPlacement`, `CfgCodes.minusItem`,
`CfgCodes.symmEmpty`, `CfgCodes.symmEmptyConfiguration`, `CfgCodes.toSym_adecEmpty`,
`CfgCodes.toSym_symmEmpty` (from `Lists/AtOne/Cfg/Encoders.lean`); `Interface.toCfg`,
`InterfaceCfg`, `InterfaceCfg.OneOutput`, `InterfaceCfg.homEquivProg`, `InterfaceCfg.of`,
`InterfaceCfg.plusItem`, `InterfaceCfg.positive`, `InterfaceCfg.toSym`,
`InterfaceCfg.toSym_homEquivProg`, `InterfaceProg.of` (from `Lists/AtOne/Cfg/Interfaces.lean`);
`CfgCodes.capEquation`, `CfgCodes.capping₁`, `CfgCodes.exists_principal_of_solvable₁`,
`CfgCodes.mk_resolvent_capping₁`, `CfgCodes.oneHub`, `CfgCodes.presents_oneHub`,
`CfgCodes.solvable_capping₁_iff`, `CfgCodes.tsum_mul_fiber`, `CfgCodes.tsum_subtype_eq_ite`,
`Programme.series_apply_eq_tsum`, `Series.execution_add_caps₁`, `Series.single_apply_eq_mul` (from
`Lists/AtOne/Cfg/Packing.lean`); `CfgCodes.exists_perm_apply_apply`,
`CfgCodes.length_literalsOn_out`, `CfgCodes.length_literalsOn_relabel`,
`CfgCodes.literalsOn_cons_literal`, `CfgCodes.literalsOn_cons_of_not_mem`,
`CfgCodes.literalsOn_eq_nil`, `CfgCodes.range_placeAt`, `Series.map_toSeries` (from
`Lists/AtOne/Cfg/PackingMorphisms.lean`); `Interface.placeAt` (from
`Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`, `CfgSeries.pushforward`,
`CfgSeries.pushforward_single`, `CfgSeries.single`, `CfgSeries.toSeries` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`);
`SortedCfgSeries`, `sortedCfgSubmonoid` (from `Lists/AtOne/Cfg/Rules.lean`); `Series.map`,
`Series.map_equiv`, `Series.single_apply_ne_zero_iff`, `literalsOn`, `signedLiteral` (from
`Lists/AtOne/Identity.lean`); `CalculusProg`, `CalculusProg.homHeads`, `CalculusProg.toSym_liesOn`
(from `Lists/AtOne/Prog/Calculus.lean`); `Interface`, `Interface.disjoint_empty_right`,
`Interface.dual`, `Interface.empty`, `Interface.place`, `Interface.range_subtype`, `Interface.sign`,
`Interface.signed`, `Interface.symbols`, `Interface.toProg`, `InterfaceProg`, `InterfaceProg.empty`,
`InterfaceProg.homEquiv`, `InterfaceProg.toSym`, `InterfaceProg.toSym_comp` (from
`Lists/AtOne/Prog/Interfaces.lean`); `InterfaceProg.hom_ext_at`, `InterfaceProg.toSym_comp_at`,
`InterfaceProg.toSym_trans` (from `Lists/AtOne/Prog/Placements.lean`); `SortedSeries`,
`sortedSubmonoid` (from `Lists/AtOne/Prog/Rules.lean`); `Series.relabel`, `Configuration.relabel`,
`Configuration.relabel_mk`, `Configuration.relabel_relabel_symm` (from
`Lists/AtOne/Relabelling.lean`); `Series.single` (from `Lists/AtOne/Scalars.lean`); `Programme`,
`Programme.Presents`, `Programme.clause`, `Programme.series`, `Programme.weight`, `Series`,
`Series.LiesOn`, `Series.execution`, `Configuration.heads`, `Configuration.heads_mk`,
`Configuration.mk_out`, `Configuration.out`, `listHeads` (from `Lists/AtOne/Series.lean`);
`Configuration`, `Configuration.mk`, `Configuration.mk_perm` (from
`Lists/ConfigurationAlgebra/Configuration.lean`); `Item.head` (from
`Lists/ConfigurationAlgebra/Matching.lean`).

Core declarations used: `Clause`, `FiniteUnification.Equation`, `FiniteUnification.FactorsThrough`,
`FiniteUnification.Principal`, `FiniteUnification.Solves`, `GroundSemantics.relabelClause`,
`Interaction.Solvable`, `Interaction.resolvent`, `Item`, `Item.literal`, `Item.rename`,
`Item.subst`, `Item.subst_var`, `Item.term`, `Item.vars`, `Literal`, `Literal.arg`, `Literal.sign`,
`Literal.symbol`, `Programme`, `Sign`, `Sign.neg`, `Sign.pos`, `Term`, `Term.subst`, `Term.symbol`,
`Term.var`, `slot`, `slot_inj`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification CategoryTheory Contraction.Logic
open Function (Embedding)
open scoped ENNReal

universe u

namespace CfgCodes

/-! ## The packing into `{b}` for `R = ∅`, for series -/

section PackEmptySeries

variable {Sym : Type u} (nil : Sym)

/-- The literal `b(nil)` on `{b}`: with the sign `+`, the literal of a packing for `R = ∅`;
read as a cap, the literal `b⁻(nil)` of `dec(∅)` and of `symm(∅)`. -/
def emptyHub (b : Sym) : ({b} : Set Sym) × Term Sym :=
  (⟨b, Set.mem_singleton b⟩, .symbol nil)

/-- **The packing of a series for `R = ∅`** (Paper III at main 58454a2a, Definition 7.9,
LOG-095): with one size list and the code `nil`, `pk_∅(σ) = ∑_E σ(E) [E, b⁺(nil)]`. -/
noncomputable def packEmptySeries (b : Sym) (σ : Series Sym) : Series Sym :=
  fun D => ∑' E, σ E *
    Series.single (Configuration.mk (InterfaceCfg.plusItem b nil :: E.out)) 1 D

/-- The clauses `[b⁺(nil), E]`, each with the weight `σ(E)`, present the packing of `σ`. -/
theorem presents_packEmptySeries (b : Sym) (σ : Series Sym) :
    (⟨fun E : {E : Configuration Sym // σ E ≠ 0} =>
        signedLiteral ({b} : Set Sym) (fun _ => Sign.pos) (emptyHub nil b) :: E.1.out,
      fun E => σ E.1⟩ : Programme Sym {E : Configuration Sym // σ E ≠ 0}).Presents
      (packEmptySeries nil b σ) := by
  funext D
  rw [Programme.series_apply_eq_tsum]
  have hs : Function.support (fun E => σ E *
      Series.single (Configuration.mk (InterfaceCfg.plusItem b nil :: E.out)) 1 D) ⊆
      {E | σ E ≠ 0} :=
    fun E hE => left_ne_zero_of_mul hE
  refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset hs)
  exact tsum_congr fun E => Series.single_apply_eq_mul _ _ _

/-- The clause `[b⁻(nil)]` of `dec(∅)`, read as a cap on `{b}`, presents it. -/
theorem presents_decEmpty (b : Sym) :
    (⟨fun _ : PUnit.{u + 1} => capLiteral ({b} : Set Sym) (fun _ => Sign.pos) (emptyHub nil b) ::
        [], fun _ => 1⟩ : Programme Sym PUnit.{u + 1}).Presents
      (Series.single (Configuration.mk [minusItem nil b]) 1) :=
  Programme.series_of_unique _

/-- The clause `[b⁻(nil), b'⁺(nil)]` of `symm(∅)`, read as a cap on `{b}`, presents it. -/
theorem presents_symmEmpty (b b' : Sym) :
    (⟨fun _ : PUnit.{u + 1} => capLiteral ({b} : Set Sym) (fun _ => Sign.pos) (emptyHub nil b) ::
        [InterfaceCfg.plusItem b' nil], fun _ => 1⟩ : Programme Sym PUnit.{u + 1}).Presents
      (Series.single (symmEmptyConfiguration nil b b') 1) :=
  Programme.series_of_unique _

/-- The identity substitution is a principal unifier of the equation `nil ≐ nil` of the capping
of `b⁺(nil)` by `b⁻(nil)`. -/
theorem principal_emptyHub (b : Sym) :
    Principal [capEquation (emptyHub nil b) (emptyHub nil b)] Term.var :=
  ⟨fun e he => by rw [List.mem_singleton.1 he]; rfl, fun ρ _ => ⟨ρ, fun _ => rfl⟩⟩

/-- An item without variables in front of a fixed list: `[x, E] = [K, x]` for `E = [K]`. -/
theorem mk_cons_out {x : Item Sym} (hx : x.vars = []) (K : Clause Sym) :
    Configuration.mk (x :: (Configuration.mk K).out) = Configuration.mk (K ++ [x]) := by
  rw [← mk_mul_mk_of_vars_eq_nil hx, Configuration.mk_out, mk_mul_mk_of_vars_eq_nil hx]
  exact Configuration.mk_perm (List.perm_append_singleton x K).symm

/-- The capping of a list with one literal on `A` by a cap is solvable or not whatever the other
items of the cap: its one equation is between the two literals on `A`. -/
theorem solvable_capping₁_congr {A : Set Sym} {sgn : Sym → Sign} {I J : Type u}
    {ℓ : I → A × Term Sym} {B : I → Clause Sym} {c : J → A × Term Sym} {C C' : J → Clause Sym}
    (i : I) (j : J) :
    (capping₁ ℓ i j).Solvable (cappedClause A sgn (fun i => [ℓ i]) B c C) ↔
      (capping₁ ℓ i j).Solvable (cappedClause A sgn (fun i => [ℓ i]) B c C') := by
  rw [solvable_capping₁_iff, solvable_capping₁_iff]

/-- **Lemma 7.10 (1), for series, for `R = ∅`** (Paper III at main 58454a2a, LOG-096): decoding
the packing of `σ` gives `σ` back, `(pk_∅(σ) + [b⁻(nil)])_{b} = σ`, when `σ` has no literal on
`b`. -/
theorem execution_packEmptySeries_add_decEmpty [DecidableEq Sym] {b : Sym} {σ : Series Sym}
    (hσb : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ≠ b) :
    (packEmptySeries nil b σ + Series.single (Configuration.mk [minusItem nil b]) 1).execution
      {b} = σ := by
  funext D
  rw [Series.execution_add_caps₁ (presents_packEmptySeries nil b σ) (presents_decEmpty nil b)
    (fun E l hl hb => hσb E.1 E.2 _ (mem_heads_of_mem_out _ hl) hb) (fun _ _ hl => by simp at hl)
    D]
  -- the residual of the clause of `E` is `E`
  have hres : ∀ (E : {E : Configuration Sym // σ E ≠ 0}) (j : PUnit.{u + 1}),
      Configuration.mk ((capping₁ (fun _ : {E : Configuration Sym // σ E ≠ 0} => emptyHub nil b)
        E j).resolvent (cappedClause ({b} : Set Sym) (fun _ => Sign.pos)
          (fun _ => [emptyHub nil b]) (fun E : {E : Configuration Sym // σ E ≠ 0} => E.1.out)
          (fun _ : PUnit.{u + 1} => emptyHub nil b) fun _ => [])) = E.1 := by
    intro E j
    rw [mk_resolvent_capping₁ (ℓ := fun _ : {E : Configuration Sym // σ E ≠ 0} => emptyHub nil b)
      (B := fun E : {E : Configuration Sym // σ E ≠ 0} => E.1.out)
      (c := fun _ : PUnit.{u + 1} => emptyHub nil b) (C := fun _ : PUnit.{u + 1} => [])
      E j (principal_emptyHub nil b), List.map_nil, List.append_nil]
    simp only [Item.subst_var]
    rw [mk_map_rename_of_injective (fun _ _ h => (slot_inj.1 h).2), Configuration.mk_out]
  by_cases hD : σ D = 0
  · rw [hD]
    exact tsum_eq_zero_iff.2 fun x => absurd (show σ x.1.1.1 = 0 by
      rw [(hres x.1.1 x.1.2).symm.trans x.2.2.2]
      exact hD) x.1.1.2
  · refine (tsum_eq_single ⟨(⟨D, hD⟩, PUnit.unit), Subsingleton.elim _ _,
      (solvable_capping₁_iff _ _).2 ⟨Term.var, rfl⟩, hres _ _⟩ fun x hx => ?_).trans (mul_one _)
    exact absurd (Subtype.ext (Prod.ext (Subtype.ext ((hres x.1.1 x.1.2).symm.trans x.2.2.2))
      (Subsingleton.elim _ _))) hx

/-- **Lemma 7.10 (2), for series, for `R = ∅`** (Paper III at main 58454a2a, LOG-096): when each
clause of `τ` has one literal on `b`, with the sign `+`, packing the decoding of `τ` into `b'` is
executing `τ` with the symmetriser onto `b'`:
`pk_∅((τ + [b⁻(nil)])_{b}) = (τ + [b⁻(nil), b'⁺(nil)])_{b}`. -/
theorem packEmptySeries_execution_decEmpty [DecidableEq Sym] {b b' : Sym} (hbb' : b' ≠ b)
    {τ : Series Sym} (hτ1 : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (hpos : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, p.2 ∈ ({b} : Set Sym) → p.1 = .pos) :
    packEmptySeries nil b'
        ((τ + Series.single (Configuration.mk [minusItem nil b]) 1).execution {b}) =
      (τ + Series.single (symmEmptyConfiguration nil b b') 1).execution {b} := by
  classical
  have hB : ∀ (F : {F : Configuration Sym // τ F ≠ 0}) l,
      Item.literal l ∈ offList {b} F.1.out → l.symbol ∉ ({b} : Set Sym) :=
    fun _ _ hl => not_mem_offList hl
  have hCdec : ∀ (_ : PUnit.{u + 1}) (l : Literal Sym), Item.literal l ∈ ([] : Clause Sym) →
      l.symbol ∉ ({b} : Set Sym) := fun _ _ hl => by simp at hl
  have hCsymm : ∀ (_ : PUnit.{u + 1}) (l : Literal Sym),
      Item.literal l ∈ [InterfaceCfg.plusItem b' nil] → l.symbol ∉ ({b} : Set Sym) := by
    intro _ l hl hb
    rw [List.mem_singleton] at hl
    cases hl
    exact hbb' hb
  funext G
  -- the right side: the clauses of `τ` against the clause of the symmetriser
  rw [Series.execution_add_caps₁ (presents_oneHub hτ1 hpos) (presents_symmEmpty nil b b') hB
    hCsymm G]
  -- the left side: the packing of the clauses of `τ` against the clause of the decoder
  show ∑' D, (τ + Series.single (Configuration.mk [minusItem nil b]) 1).execution {b} D *
    Series.single (Configuration.mk (InterfaceCfg.plusItem b' nil :: D.out)) 1 G = _
  simp_rw [Series.execution_add_caps₁ (presents_oneHub hτ1 hpos) (presents_decEmpty nil b) hB
    hCdec]
  rw [tsum_mul_fiber _ _ _ (fun x : {F : Configuration Sym // τ F ≠ 0} × PUnit.{u + 1} =>
    τ x.1.1 * 1) (fun D : Configuration Sym =>
      Series.single (Configuration.mk (InterfaceCfg.plusItem b' nil :: D.out)) 1 G)]
  rw [tsum_subtype_eq_ite _ (fun x : {F : Configuration Sym // τ F ≠ 0} × PUnit.{u + 1} =>
      τ x.1.1 * 1 * Series.single (Configuration.mk (InterfaceCfg.plusItem b' nil ::
        (Configuration.mk ((capping₁ (oneHub hτ1) x.1 x.2).resolvent
          (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
            (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
            (fun _ : PUnit.{u + 1} => emptyHub nil b) fun _ => []))).out)) 1 G),
    tsum_subtype_eq_ite _ (fun x : {F : Configuration Sym // τ F ≠ 0} × PUnit.{u + 1} =>
      τ x.1.1 * 1)]
  refine tsum_congr fun x => ?_
  have hP : (emptyHub nil b).1 = (oneHub hτ1 x.1).1 := Subsingleton.elim _ _
  by_cases hs : (capping₁ (oneHub hτ1) x.1 x.2).Solvable
      (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
        (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
        (fun _ : PUnit.{u + 1} => emptyHub nil b) fun _ => [])
  · have hs' : (capping₁ (oneHub hτ1) x.1 x.2).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
          (fun _ : PUnit.{u + 1} => emptyHub nil b) fun _ => [InterfaceCfg.plusItem b' nil]) :=
      (solvable_capping₁_congr x.1 x.2).1 hs
    obtain ⟨μ, hμ⟩ := exists_principal_of_solvable₁ hs
    have hmap : [InterfaceCfg.plusItem b' nil].map (fun y => (y.rename (slot 1)).subst μ) =
        [InterfaceCfg.plusItem b' nil] :=
      rfl
    rw [mk_resolvent_capping₁ (ℓ := oneHub hτ1)
        (B := fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
        (c := fun _ : PUnit.{u + 1} => emptyHub nil b) (C := fun _ : PUnit.{u + 1} => [])
        x.1 x.2 hμ,
      mk_resolvent_capping₁ (ℓ := oneHub hτ1)
        (B := fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
        (c := fun _ : PUnit.{u + 1} => emptyHub nil b)
        (C := fun _ : PUnit.{u + 1} => [InterfaceCfg.plusItem b' nil]) x.1 x.2 hμ,
      List.map_nil, List.append_nil, mk_cons_out rfl, hmap, ite_eq_left ⟨hP, hs⟩]
    simp only [hP, hs', true_and, Series.single]
    by_cases hG : Configuration.mk ((offList {b} x.1.1.out).map
        (fun y => (y.rename (slot 0)).subst μ) ++ [InterfaceCfg.plusItem b' nil]) = G
    · rw [ite_eq_left hG, ite_eq_left hG.symm, mul_one]
    · rw [ite_eq_right hG, ite_eq_right (Ne.symm hG), mul_zero]
  · have hs' : ¬ (capping₁ (oneHub hτ1) x.1 x.2).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
          (fun _ : PUnit.{u + 1} => emptyHub nil b) fun _ => [InterfaceCfg.plusItem b' nil]) :=
      fun h => hs ((solvable_capping₁_congr x.1 x.2).2 h)
    rw [ite_eq_right fun h => hs h.2, ite_eq_right fun h => hs' h.2.1]

/-- **The symmetriser is the packing of the decoder, for `R = ∅`** (Paper III at main 58454a2a,
the remark after Definition 7.9, `symm(R) = pk_R(dec(R))`): packing `[b⁻(nil)]` into `b'` gives
`[b⁻(nil), b'⁺(nil)]`. -/
theorem packEmptySeries_decEmpty (b b' : Sym) :
    packEmptySeries nil b' (Series.single (Configuration.mk [minusItem nil b]) 1) =
      Series.single (symmEmptyConfiguration nil b b') 1 := by
  funext D
  have h1 : Series.single (Configuration.mk [minusItem nil b]) 1
      (Configuration.mk [minusItem nil b]) = 1 := by
    simp [Series.single]
  show ∑' E, Series.single (Configuration.mk [minusItem nil b]) 1 E *
    Series.single (Configuration.mk (InterfaceCfg.plusItem b' nil :: E.out)) 1 D = _
  rw [tsum_eq_single (Configuration.mk [minusItem nil b]) fun E hE => by
      rw [not_ne_iff.1 (mt (Series.single_apply_ne_zero_iff one_ne_zero).1 hE), zero_mul],
    h1, one_mul, mk_cons_out rfl]
  rfl

/-- A head of `[b⁻(nil)]` is `b⁻`. -/
theorem decEmpty_heads {b : Sym} {E : Configuration Sym}
    (hE : Series.single (Configuration.mk [minusItem nil b]) 1 E ≠ 0) {p : Sign × Sym}
    (hp : p ∈ E.heads) : p = (.neg, b) := by
  rw [(Series.single_apply_ne_zero_iff one_ne_zero).1 hE, Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  rw [List.mem_singleton] at hy
  subst hy
  simp only [minusItem, Item.head, Option.some.injEq] at hhead
  exact hhead.symm

/-- **Decoding the symmetriser gives the decoder, for `R = ∅`**, for series: with the middle
copy `b'`, `([b⁻(nil), b'⁺(nil)] + [b'⁻(nil)])_{b'} = [b⁻(nil)]`, that is
`dec(∅) ∘ symm(∅) = dec(∅)` read in `Sym`. -/
theorem execution_symmEmpty_add_decEmpty [DecidableEq Sym] {b b' : Sym} (hbb' : b ≠ b') :
    (Series.single (symmEmptyConfiguration nil b b') 1 +
      Series.single (Configuration.mk [minusItem nil b']) 1).execution {b'} =
      Series.single (Configuration.mk [minusItem nil b]) 1 := by
  rw [← packEmptySeries_decEmpty nil b b']
  refine execution_packEmptySeries_add_decEmpty nil fun E hE p hp => ?_
  rw [decEmpty_heads nil hE hp]
  exact hbb'

/-- **The symmetriser is idempotent, for `R = ∅`**, for series: with the middle copy `b'` and
the codomain on `b''`, `([b⁻(nil), b'⁺(nil)] + [b'⁻(nil), b''⁺(nil)])_{b'} = [b⁻(nil), b''⁺(nil)]`,
that is `symm(∅) ∘ symm(∅) = symm(∅)` read in `Sym`. -/
theorem execution_symmEmpty_add_symmEmpty [DecidableEq Sym] {b b' b'' : Sym} (hbb' : b ≠ b')
    (hb'b'' : b' ≠ b'') :
    (Series.single (symmEmptyConfiguration nil b b') 1 +
      Series.single (symmEmptyConfiguration nil b' b'') 1).execution {b'} =
      Series.single (symmEmptyConfiguration nil b b'') 1 := by
  have hτ1 : ∀ F, Series.single (symmEmptyConfiguration nil b b') 1 F ≠ 0 →
      (literalsOn ({b'} : Set Sym) F.out).length = 1 := by
    intro F hF
    rw [(Series.single_apply_ne_zero_iff one_ne_zero).1 hF, length_literalsOn_out, minusItem,
      InterfaceCfg.plusItem,
      literalsOn_cons_of_not_mem ⟨.neg, b, _⟩ (fun e => hbb' (Set.mem_singleton_iff.1 e)),
      literalsOn_cons_literal ⟨.pos, b', _⟩ (Set.mem_singleton b')]
    rfl
  have hpos : ∀ F, Series.single (symmEmptyConfiguration nil b b') 1 F ≠ 0 → ∀ p ∈ F.heads,
      p.2 ∈ ({b'} : Set Sym) → p.1 = .pos := by
    intro F hF p hp hpb
    rw [(Series.single_apply_ne_zero_iff one_ne_zero).1 hF, Configuration.heads_mk] at hp
    obtain ⟨y, hy, hhead⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · simp only [minusItem, Item.head, Option.some.injEq] at hhead
      subst hhead
      exact absurd (Set.mem_singleton_iff.1 hpb) hbb'
    · simp only [InterfaceCfg.plusItem, Item.head, Option.some.injEq] at hhead
      subst hhead
      rfl
  rw [← packEmptySeries_decEmpty nil b b'', ← execution_symmEmpty_add_decEmpty nil hbb']
  exact (packEmptySeries_execution_decEmpty nil hb'b''.symm hτ1 hpos).symm

end PackEmptySeries

/-! ## The decoder, the symmetriser and the packing of `∅` in `Prog` -/

section Morphisms

variable {Sym : Type u} (nil : Sym)

/-- **The decoder of the empty interface** `dec(∅) = [b⁻(nil)] : {b} → ∅` (Paper III at main
58454a2a, Definition 7.9, LOG-095, for `R = ∅`), a morphism of `Prog`: the averaged decoder
`adec(∅)` of `Cfg` (`adecEmpty`), as `Cfg(R, S) := Prog(R, S)`. Read along any placement, it is
`[m⁻(nil)]` on the place `m` of `b` (`toSym_decEmptyProg_at`). -/
noncomputable def decEmptyProg (b : Sym) :
    InterfaceProg.of (InterfaceCfg.positive b) ⟶ InterfaceProg.empty :=
  InterfaceCfg.homEquivProg _ _ (adecEmpty nil b)

/-- Read along the symbols themselves, `dec(∅)` is `[b⁻(nil)]`. -/
theorem toSym_decEmptyProg (b : Sym) :
    InterfaceProg.toSym
        (Interface.place _ _ (Interface.disjoint_empty_right (InterfaceCfg.positive b)))
        (decEmptyProg nil b) =
      Series.single (Configuration.mk [minusItem nil b]) 1 :=
  toSym_adecEmpty nil b

/-- **Read along any placement**, `dec(∅)` is `[m⁻(nil)]`, with `m` the place of `b`. -/
theorem toSym_decEmptyProg_at (b : Sym)
    (j : (InterfaceCfg.positive b).symbols ⊕ (Interface.empty : Interface Sym).symbols ↪ Sym) :
    InterfaceProg.toSym j (decEmptyProg nil b) =
      Series.single
        (Configuration.mk [minusItem nil (j (.inl ⟨b, Finset.mem_singleton_self b⟩))]) 1 := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm Sym, e b = j (.inl ⟨b, Finset.mem_singleton_self b⟩) :=
    ⟨Equiv.swap _ _, Equiv.swap_apply_left _ _⟩
  have hpl : j = (Interface.place _ _
      (Interface.disjoint_empty_right (InterfaceCfg.positive b))).trans e.toEmbedding :=
    DFunLike.ext _ _ fun x => by
      rcases x with x | x
      · rw [show x = ⟨b, Finset.mem_singleton_self b⟩ from
          Subtype.ext (Finset.mem_singleton.1 x.2)]
        exact he.symm
      · exact isEmptyElim x
  subst hpl
  rw [InterfaceProg.toSym_trans, decEmptyProg, InterfaceCfg.toSym_homEquivProg, toSym_adecEmpty,
    Equiv.coe_toEmbedding, Series.map_toSeries]
  unfold CfgSeries.relabel
  rw [CfgSeries.pushforward_single, Configuration.relabel_mk]
  rfl

/-- **The symmetriser of the empty interface** `symm(∅) = [b⁻(nil), b'⁺(nil)] : {b} → {b}`
(Paper III at main 58454a2a, Definition 7.9, LOG-095, for `R = ∅`), a morphism of `Prog`: the
symmetriser `symm(∅)` of `Cfg` (`symmEmpty`), as `Cfg(R, S) := Prog(R, S)`. Read along any
placement, it is `[m⁻(nil), m'⁺(nil)]` on the places `m` of its domain and `m'` of its codomain
(`toSym_symmEmptyProg_at`). -/
noncomputable def symmEmptyProg [Nontrivial Sym] (b : Sym) :
    InterfaceProg.of (InterfaceCfg.positive b) ⟶ InterfaceProg.of (InterfaceCfg.positive b) :=
  InterfaceCfg.homEquivProg _ _ (symmEmpty nil b)

/-- **Read along any placement**, `symm(∅)` is `[m⁻(nil), m'⁺(nil)]`, with `m` and `m'` the
places of its domain and of its codomain. -/
theorem toSym_symmEmptyProg_at [Nontrivial Sym] (b : Sym)
    (j : (InterfaceCfg.positive b).symbols ⊕ (InterfaceCfg.positive b).symbols ↪ Sym) :
    InterfaceProg.toSym j (symmEmptyProg nil b) =
      Series.single (symmEmptyConfiguration nil (j (.inl ⟨b, Finset.mem_singleton_self b⟩))
        (j (.inr ⟨b, Finset.mem_singleton_self b⟩))) 1 := by
  classical
  have h₀ : (exists_ne b).choose ≠ b := (exists_ne b).choose_spec
  have hj : j (.inl ⟨b, Finset.mem_singleton_self b⟩) ≠
      j (.inr ⟨b, Finset.mem_singleton_self b⟩) :=
    j.injective.ne Sum.inl_ne_inr
  obtain ⟨e, he₁, he₂⟩ := exists_perm_apply_apply h₀.symm hj
  have hpl : j = (copyPlacement b _ h₀).trans e.toEmbedding :=
    DFunLike.ext _ _ fun x => by
      rcases x with x | x
      · rw [show x = ⟨b, Finset.mem_singleton_self b⟩ from
          Subtype.ext (Finset.mem_singleton.1 x.2)]
        exact he₁.symm
      · rw [show x = ⟨b, Finset.mem_singleton_self b⟩ from
          Subtype.ext (Finset.mem_singleton.1 x.2)]
        exact he₂.symm
  subst hpl
  rw [InterfaceProg.toSym_trans, symmEmptyProg, InterfaceCfg.toSym_homEquivProg,
    toSym_symmEmpty nil b _ h₀, Equiv.coe_toEmbedding, Series.map_toSeries]
  unfold CfgSeries.relabel
  rw [CfgSeries.pushforward_single, Configuration.relabel_mk]
  rfl

/-- The packing of a series on `S*` lies on `S* ⊗ {b}`. -/
theorem liesOn_packEmptySeries {S : Interface Sym} (b : Sym) {σ : Series Sym}
    (hσ : σ.LiesOn (S.dual.signed ∪ (Interface.empty : Interface Sym).signed)) :
    (packEmptySeries nil b σ).LiesOn (S.dual.signed ∪ (InterfaceCfg.positive b).signed) := by
  intro D hD p hp
  obtain ⟨E, hE⟩ : ∃ E, σ E *
      Series.single (Configuration.mk (InterfaceCfg.plusItem b nil :: E.out)) 1 D ≠ 0 :=
    not_forall.1 (mt tsum_eq_zero_iff.2 hD)
  rw [(Series.single_apply_ne_zero_iff one_ne_zero).1 (right_ne_zero_of_mul hE),
    Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  rcases List.mem_cons.1 hy with rfl | hy
  · simp only [InterfaceCfg.plusItem, Item.head, Option.some.injEq] at hhead
    subst hhead
    exact .inr ⟨Finset.mem_singleton_self b, rfl⟩
  · cases y with
    | term t => simp [Item.head] at hhead
    | literal l =>
      simp only [Item.head, Option.some.injEq] at hhead
      subst hhead
      rcases hσ E (left_ne_zero_of_mul hE) (mem_heads_of_mem_out E hy) with h | ⟨hm, -⟩
      · exact .inl h
      · exact absurd hm (Finset.notMem_empty _)

/-- **The packing of a morphism for `R = ∅`** `pk_∅(f) : S → {b}` of `f : S → ∅` (Paper III at
main 58454a2a, Definition 7.9, LOG-095), for `{b}` with the sign `+` and `S` without `b`: read
along the symbols themselves, the packing into `b` of the series of `f`
(`toSym_packEmptyProg`). -/
noncomputable def packEmptyProg {S : InterfaceProg Sym} (b : Sym)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) (f : S ⟶ InterfaceProg.empty) :
    S ⟶ InterfaceProg.of (InterfaceCfg.positive b) :=
  (InterfaceProg.homEquiv _ _ hbS).symm
    ⟨packEmptySeries nil b
      (InterfaceProg.toSym (Interface.place _ _ (Interface.disjoint_empty_right S)) f),
      liesOn_packEmptySeries nil b
        (InterfaceProg.homEquiv _ _ (Interface.disjoint_empty_right S) f).2⟩

/-- Read along the symbols themselves, the packing of `f` is the packing of its series. -/
theorem toSym_packEmptyProg {S : InterfaceProg Sym} (b : Sym)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) (f : S ⟶ InterfaceProg.empty) :
    InterfaceProg.toSym (Interface.place _ _ hbS) (packEmptyProg nil b hbS f) =
      packEmptySeries nil b
        (InterfaceProg.toSym (Interface.place _ _ (Interface.disjoint_empty_right S)) f) :=
  congrArg Subtype.val ((InterfaceProg.homEquiv _ _ hbS).apply_symm_apply _)

/-- **The packing has one output, for `R = ∅`** (Paper III at main 58454a2a, Definition 7.9,
LOG-095: `pk_∅(f) ∈ Kc(S, {b})`): each of its clauses has one literal on `b`. -/
theorem oneOutput_packEmptyProg {S : InterfaceProg Sym} {b : Sym}
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) (f : S ⟶ InterfaceProg.empty) :
    InterfaceCfg.OneOutput (Interface.place _ _ hbS) (packEmptyProg nil b hbS f) := by
  intro D hD
  rw [toSym_packEmptyProg] at hD
  have hσ := (InterfaceProg.homEquiv _ _ (Interface.disjoint_empty_right S) f).2
  obtain ⟨E, hE⟩ : ∃ E, InterfaceProg.toSym (Interface.place _ _
      (Interface.disjoint_empty_right S)) f E *
      Series.single (Configuration.mk (InterfaceCfg.plusItem b nil :: E.out)) 1 D ≠ 0 :=
    not_forall.1 (mt tsum_eq_zero_iff.2 hD)
  have hK : ∀ l, Item.literal l ∈ E.out → l.symbol ≠ b := by
    intro l hl hlb
    rcases hσ E (left_ne_zero_of_mul hE) (mem_heads_of_mem_out E hl) with ⟨hm, -⟩ | ⟨hm, -⟩
    · exact Finset.disjoint_left.1 hbS hm (Finset.mem_singleton.2 hlb)
    · exact absurd hm (Finset.notMem_empty _)
  rw [(Series.single_apply_ne_zero_iff one_ne_zero).1 (right_ne_zero_of_mul hE)]
  show (literalsOn (Set.range (Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols)))
    _).length = 1
  rw [Interface.range_subtype, show (((InterfaceCfg.positive b).symbols : Finset Sym) : Set Sym) =
    {b} from Finset.coe_singleton b, length_literalsOn_out, InterfaceCfg.plusItem,
    literalsOn_cons_literal ⟨.pos, b, _⟩ (Set.mem_singleton b), List.length_cons,
    literalsOn_eq_nil hK]
  rfl

/-- **Lemma 7.10 (1) for `R = ∅`** (Paper III at main 58454a2a, LOG-096), for `{b}` with the
sign `+` and `S` without `b`: `dec(∅) ∘ pk_∅(f) = f`, that is `packEmptyProg f ≫ decEmptyProg = f`
in diagrammatic order. -/
theorem packEmptyProg_comp_decEmptyProg {S : InterfaceProg Sym} {b : Sym}
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) (f : S ⟶ InterfaceProg.empty) :
    packEmptyProg nil b hbS f ≫ decEmptyProg nil b = f := by
  classical
  have hσ := (InterfaceProg.homEquiv _ _ (Interface.disjoint_empty_right S) f).2
  apply InterfaceProg.hom_ext_at (Interface.place _ _ (Interface.disjoint_empty_right S))
  rw [InterfaceProg.toSym_comp hbS (Interface.disjoint_empty_right S)
      (Interface.disjoint_empty_right _), toSym_packEmptyProg, toSym_decEmptyProg,
    show (((InterfaceCfg.positive b).symbols : Finset Sym) : Set Sym) = {b} from
      Finset.coe_singleton b]
  refine execution_packEmptySeries_add_decEmpty nil fun E hE p hp => ?_
  rcases hσ E hE hp with ⟨hm, -⟩ | ⟨hm, -⟩
  · exact fun hpb => Finset.disjoint_left.1 hbS hm (Finset.mem_singleton.2 hpb)
  · exact absurd hm (Finset.notMem_empty _)

/-- **Lemma 7.10 (2) for `R = ∅`** (Paper III at main 58454a2a, LOG-096), for `{b}` with the
sign `+`, `S` without `b`, and `Sym` infinite: for `h ∈ Kc(S, {b})`,
`pk_∅(dec(∅) ∘ h) = symm(∅) ∘ h`, that is `packEmptyProg (h ≫ decEmptyProg) = h ≫ symmEmptyProg`.
-/
theorem packEmptyProg_comp_eq_comp_symmEmptyProg [Infinite Sym] {S : InterfaceProg Sym} {b : Sym}
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (h : S ⟶ InterfaceProg.of (InterfaceCfg.positive b))
    (hh : InterfaceCfg.OneOutput (Interface.place _ _ hbS) h) :
    packEmptyProg nil b hbS (h ≫ decEmptyProg nil b) = h ≫ symmEmptyProg nil b := by
  classical
  obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset (insert b S.symbols)
  have hb'b : b' ≠ b := fun e => hb' (by simp [e])
  have hb'S : b' ∉ S.symbols := fun e => hb' (by simp [e])
  have hbS' : b ∉ S.symbols := fun e => Finset.disjoint_left.1 hbS e (Finset.mem_singleton_self b)
  have hSM : ∀ x y, Embedding.subtype (· ∈ S.symbols) x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun x _ e => by
    have e' : (x : Sym) = b' := e
    exact hb'S (e' ▸ x.2)
  have hSE : ∀ x y, Embedding.subtype (· ∈ S.symbols) x ≠
      Embedding.subtype (· ∈ (Interface.empty : Interface Sym).symbols) y := fun _ y =>
    isEmptyElim y
  have hSB : ∀ x y, Embedding.subtype (· ∈ S.symbols) x ≠
      Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) y := fun _ _ =>
    (Interface.place _ _ hbS).injective.ne Sum.inl_ne_inr
  have hME : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b' x ≠
      Embedding.subtype (· ∈ (Interface.empty : Interface Sym).symbols) y := fun _ y =>
    isEmptyElim y
  have hMB : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b' x ≠
      Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) y := fun _ y e =>
    hb'b (e.trans (Finset.mem_singleton.1 y.2))
  apply InterfaceProg.hom_ext_at (Interface.place _ _ hbS)
  rw [toSym_packEmptyProg]
  have hL : InterfaceProg.toSym (Interface.place _ _ (Interface.disjoint_empty_right S))
      (h ≫ decEmptyProg nil b) =
      (InterfaceProg.toSym (sumElimEmbedding _ _ hSM) h +
        Series.single (Configuration.mk [minusItem nil b']) 1).execution {b'} := by
    rw [show Interface.place _ _ (Interface.disjoint_empty_right S) =
        sumElimEmbedding _ _ hSE from rfl,
      InterfaceProg.toSym_comp_at _ _ _ hSM hSE hME, toSym_decEmptyProg_at, range_placeAt]
    rfl
  have hR : InterfaceProg.toSym (Interface.place _ _ hbS) (h ≫ symmEmptyProg nil b) =
      (InterfaceProg.toSym (sumElimEmbedding _ _ hSM) h +
        Series.single (symmEmptyConfiguration nil b' b) 1).execution {b'} := by
    rw [show Interface.place _ _ hbS = sumElimEmbedding _ _ hSB from rfl,
      InterfaceProg.toSym_comp_at _ _ _ hSM hSB hMB, toSym_symmEmptyProg_at, range_placeAt]
    rfl
  rw [hL, hR]
  refine packEmptySeries_execution_decEmpty nil hb'b.symm (fun F hF => ?_)
    (fun F hF p hp hpb => ?_)
  · have hpl : sumElimEmbedding _ _ hSM =
        (Interface.place _ _ hbS).trans (Equiv.swap b b').toEmbedding :=
      DFunLike.ext _ _ fun x => by
        rcases x with x | x
        · have hxb : (x : Sym) ≠ b := fun e => hbS' (e ▸ x.2)
          have hxb' : (x : Sym) ≠ b' := fun e => hb'S (e ▸ x.2)
          show (x : Sym) = Equiv.swap b b' x
          exact (Equiv.swap_apply_of_ne_of_ne hxb hxb').symm
        · show b' = Equiv.swap b b' x
          rw [Finset.mem_singleton.1 x.2, Equiv.swap_apply_left]
    rw [hpl, InterfaceProg.toSym_trans, Equiv.coe_toEmbedding, Series.map_equiv] at hF
    have h1 := hh _ hF
    rw [show (Set.range fun x => (Interface.place _ _ hbS) (Sum.inr x)) = {b} from ?_] at h1
    · rw [← Configuration.relabel_relabel_symm (Equiv.swap b b') F,
        show ({b'} : Set Sym) = Equiv.swap b b' '' {b} by
          rw [Set.image_singleton, Equiv.swap_apply_left],
        length_literalsOn_relabel (Equiv.swap b b').injective]
      exact h1
    · ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact Finset.mem_singleton.1 x.2
      · intro hy
        exact ⟨⟨b, Finset.mem_singleton_self b⟩, (Set.mem_singleton_iff.1 hy).symm⟩
  · obtain ⟨x, hx, hs⟩ := CalculusProg.toSym_liesOn _ h.hom F hF hp
    rcases x with x | x
    · have hx' : p.2 ∈ S.symbols := by
        rw [← hx]
        exact x.2
      exact absurd (Set.mem_singleton_iff.1 hpb ▸ hx') hb'S
    · exact hs

/-- The packing is fixed by the symmetriser, for `R = ∅`: `symm(∅) ∘ pk_∅(f) = pk_∅(f)`, by (1)
and (2). -/
theorem packEmptyProg_comp_symmEmptyProg [Infinite Sym] {S : InterfaceProg Sym} {b : Sym}
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) (f : S ⟶ InterfaceProg.empty) :
    packEmptyProg nil b hbS f ≫ symmEmptyProg nil b = packEmptyProg nil b hbS f :=
  (packEmptyProg_comp_eq_comp_symmEmptyProg nil hbS _
    (oneOutput_packEmptyProg nil hbS f)).symm.trans
      (congrArg (packEmptyProg nil b hbS) (packEmptyProg_comp_decEmptyProg nil hbS f))

/-- **Lemma 7.10 (3), first sentence, first half, for `R = ∅`** (Paper III at main 58454a2a,
LOG-096), for `Sym` infinite: `symm(∅) ∘ symm(∅) = symm(∅)`. -/
theorem symmEmptyProg_comp_symmEmptyProg [Infinite Sym] (b : Sym) :
    symmEmptyProg nil b ≫ symmEmptyProg nil b = symmEmptyProg nil b := by
  classical
  obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset ({b} : Finset Sym)
  obtain ⟨b'', hb''⟩ := Infinite.exists_notMem_finset ({b, b'} : Finset Sym)
  have hbb' : b ≠ b' := fun e => hb' (by simp [e])
  have hb'b'' : b' ≠ b'' := fun e => hb'' (by simp [e])
  have hbb'' : b ≠ b'' := fun e => hb'' (by simp [e])
  have hBM : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun _ _ => hbb'
  have hBT : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b x ≠
      (InterfaceCfg.positive b).placeAt rfl b'' y := fun _ _ => hbb''
  have hMT : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b' x ≠
      (InterfaceCfg.positive b).placeAt rfl b'' y := fun _ _ => hb'b''
  apply InterfaceProg.hom_ext_at (sumElimEmbedding _ _ hBT)
  rw [InterfaceProg.toSym_comp_at _ _ _ hBM hBT hMT, toSym_symmEmptyProg_at,
    toSym_symmEmptyProg_at, toSym_symmEmptyProg_at, range_placeAt]
  exact execution_symmEmpty_add_symmEmpty nil hbb' hb'b''

/-- **Lemma 7.10 (3), first sentence, second half, for `R = ∅`** (Paper III at main 58454a2a,
LOG-096), for `{b}` with the sign `+` and `Sym` with two symbols: `dec(∅) ∘ symm(∅) = dec(∅)`. -/
theorem symmEmptyProg_comp_decEmptyProg [Nontrivial Sym] (b : Sym) :
    symmEmptyProg nil b ≫ decEmptyProg nil b = decEmptyProg nil b := by
  classical
  obtain ⟨b', hb'⟩ := exists_ne b
  have hBM : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun _ _ => hb'.symm
  have hBE : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b x ≠
      Embedding.subtype (· ∈ (Interface.empty : Interface Sym).symbols) y := fun _ y =>
    isEmptyElim y
  have hME : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b' x ≠
      Embedding.subtype (· ∈ (Interface.empty : Interface Sym).symbols) y := fun _ y =>
    isEmptyElim y
  apply InterfaceProg.hom_ext_at (sumElimEmbedding _ _ hBE)
  rw [InterfaceProg.toSym_comp_at _ _ _ hBM hBE hME, toSym_symmEmptyProg_at,
    toSym_decEmptyProg_at, toSym_decEmptyProg_at, range_placeAt]
  exact execution_symmEmpty_add_decEmpty nil hb'.symm

/-- **Lemma 7.10 (3), second sentence, for `R = ∅`** (Paper III at main 58454a2a, LOG-096), for
`{b}` with the sign `+`, `S` without `b`, and `Sym` infinite: `h ↦ dec(∅) ∘ h` is a bijection
from the `h ∈ Kc(S, {b})` with `symm(∅) ∘ h = h` onto `Prog(S, ∅)`, with the inverse `pk_∅`. -/
noncomputable def packEmptyEquiv [Infinite Sym] {S : InterfaceProg Sym} {b : Sym}
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) :
    {h : S ⟶ InterfaceProg.of (InterfaceCfg.positive b) //
      InterfaceCfg.OneOutput (Interface.place _ _ hbS) h ∧ h ≫ symmEmptyProg nil b = h} ≃
      (S ⟶ InterfaceProg.empty) where
  toFun h := h.1 ≫ decEmptyProg nil b
  invFun f := ⟨packEmptyProg nil b hbS f, oneOutput_packEmptyProg nil hbS f,
    packEmptyProg_comp_symmEmptyProg nil hbS f⟩
  left_inv h := Subtype.ext
    ((packEmptyProg_comp_eq_comp_symmEmptyProg nil hbS h.1 h.2.1).trans h.2.2)
  right_inv f := packEmptyProg_comp_decEmptyProg nil hbS f

/-- The bijection of Lemma 7.10 (3) for `R = ∅` is `h ↦ dec(∅) ∘ h`. -/
theorem packEmptyEquiv_apply [Infinite Sym] {S : InterfaceProg Sym} {b : Sym}
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (h : {h : S ⟶ InterfaceProg.of (InterfaceCfg.positive b) //
      InterfaceCfg.OneOutput (Interface.place _ _ hbS) h ∧ h ≫ symmEmptyProg nil b = h}) :
    packEmptyEquiv nil hbS h = h.1 ≫ decEmptyProg nil b :=
  rfl

/-- The inverse of the bijection of Lemma 7.10 (3) for `R = ∅` is `pk_∅`. -/
theorem packEmptyEquiv_symm_apply [Infinite Sym] {S : InterfaceProg Sym} {b : Sym}
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) (f : S ⟶ InterfaceProg.empty) :
    ((packEmptyEquiv nil hbS).symm f).1 = packEmptyProg nil b hbS f :=
  rfl

end Morphisms

end CfgCodes

end Contraction.AtOne
