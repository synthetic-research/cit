import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Interfaces
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Relabelling

/-!
# Morphisms of `Cfg` read along any placement

Paper III (Logic) at main 58454a2a, Section 8. By Definition 8.1 (LOG-125) the morphisms `R → S`
of `Cfg` between interfaces are those of `Prog`, read in `Sym` along a placement of the symbols of
`R` and of `S` (`InterfaceCfg.toSym`). The proof of Theorem 8.7 (LOG-132) composes them with the
symbols of an interface moved to copies; this module reads the morphisms along any placement.

* **Moving the placement** (`InterfaceCfg.toSym_trans`): read along `e ∘ i`, a morphism is its
  reading along `i` with the symbols of its literals moved by `e` (`CfgSeries.relabel`). It comes
  from the same law for the sorted series (`SortedCfgSeries.unsort_mapHeads`) and for the
  morphisms of Cfg of the calculus (`CalculusCfg.toSym_trans`).
* **Morphisms from series** (`InterfaceCfg.homEquivAt`): read along any placement `i`, the
  morphisms `R → S` are the series that lie on `R* ⊗ S` placed along `i`. `InterfaceCfg.ofSym` is
  the morphism of such a series, and `InterfaceCfg.toSym_ofSym` reads it back.
* **Composition** (`InterfaceCfg.toSym_comp_at`): for placements that keep the three interfaces
  apart, the reading of `f ≫ g` is the expectation, on the placed symbols of the middle
  interface, of the product of the readings of `f` and `g`; `InterfaceCfg.toSym_comp` is the case
  of the placements by the symbols themselves.
* **One symbol** (`Interface.single`, `Interface.placeAt`): the interface `{a}` with the sign
  `s`, and the placement of the one symbol of an interface on any symbol.

Package declarations used: `Logic.Prog.Hom.series`, `Logic.Prog.ports` (from
`ExecutionRules/Category.lean`); `Logic.ExecutionRules.relabel`,
`Logic.ExecutionRules.relabel_relabel`, `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`CalculusCfg` (from `Lists/AtOne/Cfg/Category.lean`); `CfgSeries.expect` (from
`Lists/AtOne/Cfg/Expectation.lean`); `CalculusCfg.toSym`, `CalculusCfg.toSym_comp`,
`Interface.toCfg`, `InterfaceCfg`, `InterfaceCfg.homEquivProg`, `InterfaceCfg.liesOnEquiv`,
`InterfaceCfg.of`, `InterfaceCfg.toSym`, `InterfaceProg.of`, `SortedCfgSeries.unsort`,
`SortedCfgSeries.unsort_eq_of_val_eq`, `SortedCfgSeries.val_eq_pushforward_unsort` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `CfgSeries`, `CfgSeries.ofSeries`, `CfgSeries.pushforward`,
`CfgSeries.toSeries` (from `Lists/AtOne/Cfg/Product.lean`); `CfgSeries.relabel` (from
`Lists/AtOne/Cfg/Relabelling.lean`); `SortedCfgSeries`, `SortedCfgSeries.executionRules`,
`SortedCfgSeries.headMap`, `SortedCfgSeries.mapHeads`, `SortedCfgSeries.mapHeads_val`,
`SortedCfgSeries.val`, `sortedCfgSubmonoid` (from `Lists/AtOne/Cfg/Rules.lean`); `CalculusProg`,
`CalculusProg.homEquiv`, `CalculusProg.homHeads`, `Configuration.sort` (from
`Lists/AtOne/Prog/Calculus.lean`); `Interface`, `Interface.symbols`, `Interface.toProg`,
`InterfaceProg` (from `Lists/AtOne/Prog/Interfaces.lean`); `SortedSeries`,
`SortedSeries.executionRules`, `sortedSubmonoid` (from `Lists/AtOne/Prog/Rules.lean`);
`Series.pushforward`, `Series.pushforward_pushforward`, `Configuration.mapSymbols`,
`Configuration.mapSymbols_mapSymbols`, `Configuration.relabel_eq_mapSymbols` (from
`Lists/AtOne/Prog/Symbols.lean`); `Configuration.relabel` (from `Lists/AtOne/Relabelling.lean`);
`Series`, `Series.LiesOn` (from `Lists/AtOne/Series.lean`); `Configuration` (from
`Lists/ConfigurationAlgebra/Configuration.lean`).

Core declarations used: `Sign`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification CategoryTheory Contraction.Logic
open Function (Embedding)
open scoped ENNReal

universe u

namespace SortedCfgSeries

variable {Sym : Type u}

/-- Sorting after relabelling is relabelling the heads after sorting. -/
theorem sort_relabel (ρ : Sym → Sym) (E : Configuration Sym) :
    (E.relabel ρ).sort = headMap ρ E.sort := by
  rw [Configuration.relabel_eq_mapSymbols, Configuration.sort, Configuration.sort,
    Configuration.mapSymbols_mapSymbols]
  show _ = Configuration.mapSymbols (Sum.map ρ id) (Sum.map ρ id)
    (Configuration.mapSymbols Sum.inl Sum.inr E)
  rw [Configuration.mapSymbols_mapSymbols]
  rfl

/-- **Relabelling the heads of a sorted series relabels its reading in `Sym`.** -/
theorem unsort_mapHeads (ρ : Sym → Sym) (τ : SortedCfgSeries Sym Sym) :
    unsort (mapHeads ρ τ) = CfgSeries.relabel ρ (unsort τ) := by
  apply unsort_eq_of_val_eq
  rw [mapHeads_val, val_eq_pushforward_unsort τ]
  show CfgSeries.ofSeries (Series.pushforward _ (Series.pushforward _ _)) =
    CfgSeries.ofSeries (Series.pushforward _ (Series.pushforward _ _))
  have h : (headMap ρ ∘ Configuration.sort : Configuration Sym → Configuration (Sym ⊕ Sym)) =
      Configuration.sort ∘ Configuration.relabel ρ :=
    funext fun E => (sort_relabel ρ E).symm
  rw [Series.pushforward_pushforward, Series.pushforward_pushforward, h]

end SortedCfgSeries

namespace CalculusCfg

variable {Sym : Type u}

/-- **Moving a placement along an embedding of the symbols relabels the reading.** -/
theorem toSym_trans {R S : CalculusCfg Sym} (i : R.ports ⊕ S.ports ↪ Sym) (e : Sym ↪ Sym)
    (f : R ⟶ S) : toSym (i.trans e) f = CfgSeries.relabel e (toSym i f) := by
  unfold toSym
  rw [← ExecutionRules.relabel_relabel]
  exact SortedCfgSeries.unsort_mapHeads e _

end CalculusCfg

namespace InterfaceCfg

variable {Sym : Type u}

/-- **Moving a placement along an embedding of the symbols relabels the reading**: read along
`e ∘ i`, a morphism is its reading along `i` with the symbols of its literals moved by `e`. -/
theorem toSym_trans {R S : InterfaceCfg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym) (e : Sym ↪ Sym)
    (f : R ⟶ S) : toSym (i.trans e) f = CfgSeries.relabel e (toSym i f) :=
  CalculusCfg.toSym_trans (R := Interface.toCfg R) (S := Interface.toCfg S) i e f.hom

/-- **The morphisms `R → S` along any placement** (Paper III at main 58454a2a, Definition 8.1,
LOG-125, `Cfg(R, S) := Prog(R, S)`): read in `Sym` along a placement `i` of the symbols of `R`
and of `S`, they are the series that lie on `R* ⊗ S` placed along `i`. -/
noncomputable def homEquivAt {R S : InterfaceCfg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym) :
    (R ⟶ S) ≃ {σ : CfgSeries Sym // (CfgSeries.toSeries σ).LiesOn
      (CalculusProg.homHeads (R := Interface.toProg R) (S := Interface.toProg S) i)} :=
  (homEquivProg R S).trans
    ((InducedCategory.homEquiv (X := InterfaceProg.of R) (Y := InterfaceProg.of S)).trans
      ((CalculusProg.homEquiv i).trans (liesOnEquiv _)))

/-- `homEquivAt i` sends a morphism to its reading along `i`. -/
theorem homEquivAt_apply {R S : InterfaceCfg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : R ⟶ S) : (homEquivAt i f).1 = toSym i f :=
  rfl

/-- The morphism of a series that lies on `R* ⊗ S` placed along `i`. -/
noncomputable def ofSym {R S : InterfaceCfg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (σ : CfgSeries Sym)
    (hσ : (CfgSeries.toSeries σ).LiesOn
      (CalculusProg.homHeads (R := Interface.toProg R) (S := Interface.toProg S) i)) :
    R ⟶ S :=
  (homEquivAt i).symm ⟨σ, hσ⟩

/-- Read along `i`, the morphism of a series is the series. -/
theorem toSym_ofSym {R S : InterfaceCfg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (σ : CfgSeries Sym)
    (hσ : (CfgSeries.toSeries σ).LiesOn
      (CalculusProg.homHeads (R := Interface.toProg R) (S := Interface.toProg S) i)) :
    toSym i (ofSym i σ hσ) = σ :=
  congrArg Subtype.val ((homEquivAt i).apply_symm_apply ⟨σ, hσ⟩)

/-- **Composition, read along any placements** (`toSym_comp` places each interface on its own
symbols): read along `iR` and `iQ`, `f ≫ g` is the expectation, on the symbols of `S` placed along
`iS`, of the product of the readings of `f` and of `g`. -/
theorem toSym_comp_at {R S Q : InterfaceCfg Sym} (iR : R.symbols ↪ Sym) (iS : S.symbols ↪ Sym)
    (iQ : Q.symbols ↪ Sym) (hRS : ∀ a b, iR a ≠ iS b) (hRQ : ∀ a b, iR a ≠ iQ b)
    (hSQ : ∀ a b, iS a ≠ iQ b) (f : R ⟶ S) (g : S ⟶ Q) :
    toSym (sumElimEmbedding iR iQ hRQ) (f ≫ g) =
      CfgSeries.expect (Set.range iS)
        (toSym (sumElimEmbedding iR iS hRS) f * toSym (sumElimEmbedding iS iQ hSQ) g) :=
  CalculusCfg.toSym_comp (R := Interface.toCfg R) (S := Interface.toCfg S)
    (Q := Interface.toCfg Q) iR iS iQ hRS hRQ hSQ f.hom g.hom

end InterfaceCfg

/-! ## Interfaces with one symbol -/

namespace Interface

variable {Sym : Type u}

/-- The interface `{a}` with the sign `s`. -/
def single (a : Sym) (s : Sign) : Interface Sym :=
  ⟨{a}, fun _ => s⟩

/-- The placement of the one symbol of an interface `R` with `R.symbols = {a}` on a symbol
`a'`. -/
def placeAt (R : Interface Sym) {a : Sym}
    (hR : R.symbols = {a}) (a' : Sym) : R.symbols ↪ Sym :=
  ⟨fun _ => a', fun x y _ => Subtype.ext <|
    (Finset.mem_singleton.1 (show (x : Sym) ∈ ({a} : Finset Sym) from hR ▸ x.2)).trans
      (Finset.mem_singleton.1 (show (y : Sym) ∈ ({a} : Finset Sym) from hR ▸ y.2)).symm⟩

/-- A sum over the one symbol of `{a}` is its term at `a`. -/
theorem sum_single_symbols {M : Type*} [AddCommMonoid M] (a : Sym) (s : Sign)
    (f : (Interface.single a s).symbols → M) : ∑ x, f x = f ⟨a, Finset.mem_singleton_self a⟩ := by
  have : Subsingleton (Interface.single a s).symbols := ⟨fun x y =>
    Subtype.ext ((Finset.mem_singleton.1 x.2).trans (Finset.mem_singleton.1 y.2).symm)⟩
  exact Fintype.sum_subsingleton f _

end Interface

end Contraction.AtOne
