import TranscendentalSyntaxMathlib.ExecutionRules.WiresAlong
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Placements
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.WireFans

/-!
# Wires along a map of the symbols, read in `Sym`, and the identity laws

Paper III (Logic) at main c21fa109, Section 8.2, the paragraph before Theorem 8.7 (LOG-132): the
morphisms `e^{Δ_R}` and `μ_R^{(2)}` of `Cfg` are exponentials of the wires of
`ExecutionRules/WiresAlong.lean`. This module makes such exponentials morphisms of `Cfg`, reads them
in `Sym` along placements, and proves that composing with them relabels, for the proofs of
`Cfg/Bimonoids.lean` and `Cfg/OneLiteral.lean`.

* **Readings of wires** (`CalculusProg.toSym_wiresAlong`, `CalculusProg.toSym_cowiresAlong`,
  `CfgSeries.ofSeries_sum_wireSeries`): in `Prog`, and then under the product, the wires along or
  against a map, read along a placement, are the sums of the wires between the placed symbols.
* **The morphisms of `Cfg`** (`InterfaceCfg.wiresAlong`, `InterfaceCfg.cowiresAlong`): the
  exponentials of those wires, read along placements as exponentials of sums of wires
  (`InterfaceCfg.toSym_wiresAlong`, `InterfaceCfg.toSym_cowiresAlong`); the identity is the wires
  along the identity map (`InterfaceCfg.wiresAlong_id`, `InterfaceCfg.toSym_id_at`).
* **The signs of a reading** (`InterfaceCfg.sign_of_mem_heads`): the literals of a morphism on the
  place of a symbol have the sign of the symbol, the opposite one for the domain.
* **The identity laws** (`InterfaceCfg.toSym_comp_of_toSym_eq_exp`,
  `InterfaceCfg.toSym_comp_eq_relabel_of_toSym_eq_exp`): composing, first or last, with a morphism
  that reads as the exponential of wires that meet each placed symbol of the shared interface once
  relabels the reading of the other morphism along the wires.

Package declarations used: the field `Logic.Prog.Hom.series`, `Logic.Prog.homSign`, the field
`Logic.Prog.ports`, the field `Logic.Prog.sign` (from `ExecutionRules/Category.lean`);
`Logic.ExecutionRules.relabel_signedWire`, `Logic.ExecutionRules.wire`, `Logic.signedWire`,
`Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`); `Logic.Prog.cowiresAlong`,
`Logic.Prog.wiresAlong` (from `ExecutionRules/WiresAlong.lean`); `InterfaceCfg`,
`InterfaceCfg.empty`, `InterfaceCfg.exponential`, `InterfaceCfg.exponential_id`,
`InterfaceCfg.toSym`, `InterfaceCfg.toSym_exponential`, `InterfaceProg.of` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `InterfaceCfg.homEquivAt`, `InterfaceCfg.toSym_comp_at` (from
`Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`, `CfgSeries.exp`, `CfgSeries.ofSeries`,
`CfgSeries.ofSeries_add`, `CfgSeries.single` (from `Lists/AtOne/Cfg/Product.lean`);
`CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`); `CfgWires.wireConfiguration_flip`
(from `Lists/AtOne/Cfg/Splitting.lean`); `CfgSeries.expect_mul_exp_sum_wire` (from
`Lists/AtOne/Cfg/WireFans.lean`); `CfgWires.wireConfiguration` (from `Lists/AtOne/Cfg/Wires.lean`);
`CalculusProg`, `CalculusProg.toSym` (from `Lists/AtOne/Prog/Calculus.lean`);
`CalculusProg.sortSeries_symm_signedWire`, `CalculusProg.wireSeries`, the field `Interface.sign`,
the field `Interface.symbols`, `Interface.toProg` (from `Lists/AtOne/Prog/Interfaces.lean`);
`Configuration.heads` (from `Lists/AtOne/Series.lean`); `Configuration` (from
`Lists/ConfigurationAlgebra/Configuration.lean`).

Core declarations used: `Sign`, `Sign.flip`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Contraction.Logic
open Function (Embedding)
open scoped ENNReal

universe u

namespace CalculusProg

variable {Sym : Type u}

/-- The wires along a map, read in `Sym`. -/
theorem toSym_wiresAlong {R S : CalculusProg Sym} (i : R.ports ⊕ S.ports ↪ Sym)
    (φ : R.ports → S.ports) (hφ : ∀ a, S.sign (φ a) = R.sign a) :
    CalculusProg.toSym i (Prog.wiresAlong φ hφ) =
      ∑ a, wireSeries (R.sign a) (i (Sum.inl a)) (i (Sum.inr (φ a))) := by
  unfold CalculusProg.toSym
  rw [show (Prog.wiresAlong φ hφ).series = ∑ a, signedWire ExecutionRules.wire
    (R.sign a) (Sum.inl a) (Sum.inr (φ a)) from rfl, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ExecutionRules.relabel_signedWire]
  exact sortSeries_symm_signedWire _ _ _

/-- The wires against a map, read in `Sym`. -/
theorem toSym_cowiresAlong {R S : CalculusProg Sym} (i : R.ports ⊕ S.ports ↪ Sym)
    (ψ : S.ports → R.ports) (hψ : ∀ b, R.sign (ψ b) = S.sign b) :
    CalculusProg.toSym i (Prog.cowiresAlong ψ hψ) =
      ∑ b, wireSeries (S.sign b) (i (Sum.inl (ψ b))) (i (Sum.inr b)) := by
  unfold CalculusProg.toSym
  rw [show (Prog.cowiresAlong ψ hψ).series = ∑ b, signedWire ExecutionRules.wire
    (S.sign b) (Sum.inl (ψ b)) (Sum.inr b) from rfl, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ExecutionRules.relabel_signedWire]
  exact sortSeries_symm_signedWire _ _ _

end CalculusProg

namespace CfgSeries

variable {Sym : Type u}

/-- A sum of wires of `Prog`, read under the product. -/
theorem ofSeries_sum_wireSeries {T : Type*} (U : Finset T) (sg : T → Sign) (a b : T → Sym) :
    ofSeries (∑ t ∈ U, CalculusProg.wireSeries (sg t) (a t) (b t)) =
      ∑ t ∈ U, single (CfgWires.wireConfiguration (sg t) (a t) (b t)) 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => rfl
  | insert t U ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, ofSeries_add, ih]; rfl

end CfgSeries

namespace InterfaceCfg

variable {Sym : Type u}

/-- **The wires along a map of the symbols**, a morphism of `Cfg`: the exponential of
`Prog.wiresAlong`. -/
noncomputable def wiresAlong {R S : InterfaceCfg Sym} (φ : R.symbols → S.symbols)
    (hφ : ∀ a, S.sign (φ a) = R.sign a) : R ⟶ S :=
  exponential (R := InterfaceProg.of R) (S := InterfaceProg.of S) (InducedCategory.homMk
    (Prog.wiresAlong (R := Interface.toProg R) (S := Interface.toProg S) φ hφ))

/-- **The wires against a map of the symbols**, a morphism of `Cfg`: the exponential of
`Prog.cowiresAlong`. -/
noncomputable def cowiresAlong {R S : InterfaceCfg Sym} (ψ : S.symbols → R.symbols)
    (hψ : ∀ b, R.sign (ψ b) = S.sign b) : R ⟶ S :=
  exponential (R := InterfaceProg.of R) (S := InterfaceProg.of S) (InducedCategory.homMk
    (Prog.cowiresAlong (R := Interface.toProg R) (S := Interface.toProg S) ψ hψ))

/-- The wires along a map, read in `Sym`: the exponential of the wires. -/
theorem toSym_wiresAlong {R S : InterfaceCfg Sym} (iR : R.symbols ↪ Sym) (iS : S.symbols ↪ Sym)
    (h : ∀ a b, iR a ≠ iS b) (φ : R.symbols → S.symbols) (hφ : ∀ a, S.sign (φ a) = R.sign a) :
    toSym (sumElimEmbedding iR iS h) (wiresAlong φ hφ) = CfgSeries.exp
      (∑ a, CfgSeries.single (CfgWires.wireConfiguration (R.sign a) (iR a) (iS (φ a))) 1) := by
  rw [wiresAlong, toSym_exponential]
  congr 1
  exact (congrArg CfgSeries.ofSeries (CalculusProg.toSym_wiresAlong
    (R := Interface.toProg R) (S := Interface.toProg S) _ φ hφ)).trans
      (CfgSeries.ofSeries_sum_wireSeries _ _ _ _)

/-- The wires against a map, read in `Sym`: the exponential of the wires. -/
theorem toSym_cowiresAlong {R S : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (h : ∀ a b, iR a ≠ iS b) (ψ : S.symbols → R.symbols)
    (hψ : ∀ b, R.sign (ψ b) = S.sign b) :
    toSym (sumElimEmbedding iR iS h) (cowiresAlong ψ hψ) = CfgSeries.exp
      (∑ b, CfgSeries.single (CfgWires.wireConfiguration (S.sign b) (iR (ψ b)) (iS b)) 1) := by
  rw [cowiresAlong, toSym_exponential]
  congr 1
  exact (congrArg CfgSeries.ofSeries (CalculusProg.toSym_cowiresAlong
    (R := Interface.toProg R) (S := Interface.toProg S) _ ψ hψ)).trans
      (CfgSeries.ofSeries_sum_wireSeries _ _ _ _)

/-- The identity is the wires along the identity map. -/
theorem wiresAlong_id (R : InterfaceCfg Sym) :
    wiresAlong (R := R) (S := R) id (fun _ => rfl) = 𝟙 R :=
  exponential_id (InterfaceProg.of R)

/-- **The identity, read along any placement**: the exponential of the wires. -/
theorem toSym_id_at (R : InterfaceCfg Sym) (iR d : R.symbols ↪ Sym) (h : ∀ a b, iR a ≠ d b) :
    toSym (sumElimEmbedding iR d h) (𝟙 R) = CfgSeries.exp
      (∑ a, CfgSeries.single (CfgWires.wireConfiguration (R.sign a) (iR a) (d a)) 1) := by
  rw [← wiresAlong_id, toSym_wiresAlong]
  rfl

/-- **The signs of a reading**: the literals of a morphism on the place of a symbol have the sign
of the symbol, opposite for the domain. -/
theorem sign_of_mem_heads {R S : InterfaceCfg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : R ⟶ S) {K : Configuration Sym} (hK : toSym i f K ≠ 0) {s : Sign}
    {x : R.symbols ⊕ S.symbols} (h : (s, i x) ∈ K.heads) :
    s = Prog.homSign (Interface.toProg R) (Interface.toProg S) x := by
  obtain ⟨x', hx', hs⟩ := (homEquivAt i f).2 K hK h
  rw [i.injective hx'] at hs
  exact hs

/-- **Wires first relabel** (the identity law): if the reading of `W : R → S` along `iR` and `iS`
is the exponential of wires `u t → v t` that reach each placed symbol of `S` once, from symbols
placed by `iR`, then `W ≫ g`, read along `iR` and `k`, is the reading of `g` with each `v t`
relabelled to `u t`. -/
theorem toSym_comp_of_toSym_eq_exp {R S Q : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (k : Q.symbols ↪ Sym) (hRS : ∀ a b, iR a ≠ iS b)
    (hRk : ∀ a b, iR a ≠ k b) (hSk : ∀ a b, iS a ≠ k b) {W : R ⟶ S} {T : Type*} [Fintype T]
    (sg : T → Sign) (u v : T → Sym)
    (hW : toSym (sumElimEmbedding iR iS hRS) W =
      CfgSeries.exp (∑ t, CfgSeries.single (CfgWires.wireConfiguration (sg t) (u t) (v t)) 1))
    (hv : Function.Injective v) (hvS : Set.range v = Set.range iS) (hu : ∀ t, u t ∈ Set.range iR)
    (hsg : ∀ t b, v t = iS b → sg t = S.sign b) (g : S ⟶ Q) (ρ : Sym → Sym)
    (hρv : ∀ t, ρ (v t) = u t) (hρ : ∀ c, (∀ t, v t ≠ c) → ρ c = c) :
    toSym (sumElimEmbedding iR k hRk) (W ≫ g) =
      CfgSeries.relabel ρ (toSym (sumElimEmbedding iS k hSk) g) := by
  rw [toSym_comp_at iR iS k hRS hRk hSk, hW, mul_comm, ← hvS]
  simp only [← CfgWires.wireConfiguration_flip (sg _) (u _) (v _)]
  refine CfgSeries.expect_mul_exp_sum_wire v u (fun t => (sg t).flip) hv (fun t t' h => ?_) _
    (fun K hK t s' hs' => ?_) ρ hρv hρ
  · obtain ⟨a, ha⟩ := hu t'
    obtain ⟨b, hb⟩ : v t ∈ Set.range iS := hvS ▸ Set.mem_range_self t
    exact hRS a b (ha.trans (h.trans hb.symm))
  · obtain ⟨b, hb⟩ : v t ∈ Set.range iS := hvS ▸ Set.mem_range_self t
    rw [← hb] at hs'
    rw [sign_of_mem_heads (sumElimEmbedding iS k hSk) g hK (x := Sum.inl b) hs', hsg t b hb.symm]
    rfl

/-- **Wires last relabel** (the identity law): if the reading of `W : R → S` along `iR` and `iS`
is the exponential of wires `u t → v t` that leave each placed symbol of `R` once, towards
symbols placed by `iS`, then `f ≫ W`, read along `j` and `iS`, is the reading of `f` with each
`u t` relabelled to `v t`. -/
theorem toSym_comp_eq_relabel_of_toSym_eq_exp {P R S : InterfaceCfg Sym} (j : P.symbols ↪ Sym)
    (iR : R.symbols ↪ Sym) (iS : S.symbols ↪ Sym) (hjR : ∀ a b, j a ≠ iR b)
    (hjS : ∀ a b, j a ≠ iS b) (hRS : ∀ a b, iR a ≠ iS b) (f : P ⟶ R) {W : R ⟶ S} {T : Type*}
    [Fintype T] (sg : T → Sign) (u v : T → Sym)
    (hW : toSym (sumElimEmbedding iR iS hRS) W =
      CfgSeries.exp (∑ t, CfgSeries.single (CfgWires.wireConfiguration (sg t) (u t) (v t)) 1))
    (hu : Function.Injective u) (huR : Set.range u = Set.range iR) (hv : ∀ t, v t ∈ Set.range iS)
    (hsg : ∀ t a, u t = iR a → sg t = R.sign a) (ρ : Sym → Sym) (hρu : ∀ t, ρ (u t) = v t)
    (hρ : ∀ c, (∀ t, u t ≠ c) → ρ c = c) :
    toSym (sumElimEmbedding j iS hjS) (f ≫ W) =
      CfgSeries.relabel ρ (toSym (sumElimEmbedding j iR hjR) f) := by
  rw [toSym_comp_at j iR iS hjR hjS hRS, hW, ← huR]
  refine CfgSeries.expect_mul_exp_sum_wire u v sg hu (fun t t' h => ?_) _
    (fun K hK t s' hs' => ?_) ρ hρu hρ
  · obtain ⟨b, hb⟩ := hv t'
    obtain ⟨a, ha⟩ : u t ∈ Set.range iR := huR ▸ Set.mem_range_self t
    exact hRS a b (ha.trans (h.symm.trans hb.symm))
  · obtain ⟨a, ha⟩ : u t ∈ Set.range iR := huR ▸ Set.mem_range_self t
    rw [← ha] at hs'
    rw [sign_of_mem_heads (sumElimEmbedding j iR hjR) f hK (x := Sum.inr a) hs', hsg t a ha.symm]
    rfl

end InterfaceCfg

end Contraction.AtOne
