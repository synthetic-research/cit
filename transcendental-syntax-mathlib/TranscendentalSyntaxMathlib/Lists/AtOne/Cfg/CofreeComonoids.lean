import TranscendentalSyntaxMathlib.Algebra.CofreeComonoids
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Karoubi

/-!
# Cofree commutative comonoids in Kar(Cfg)

Paper III (Logic) at main 53df42cb, Theorem 8.7 (3) (LOG-132) in `Kar(Cfg)`, for `Sym`
infinite. `Kar(Cfg)` is symmetric monoidal (`KarCfg.symmetricCategory`) and its idempotents
split, as in every Karoubi envelope (Mathlib's `Karoubi`), so the first sentence of (3), proved
for every braided monoidal category in which idempotents split
(`CofreeCommComon.nonempty_of_retract`), holds in `Kar(Cfg)`: a retract of an object of
`Kar(Cfg)` with a cofree commutative comonoid has one
(`KarCfg.nonempty_cofreeCommComon_of_retract`). The second sentence of (3), that every object of
`Kar(Cfg)` has a cofree commutative comonoid, uses (1) and (2), which are not here.

Package declarations used: `Contraction.CofreeCommComon` and
`Contraction.CofreeCommComon.nonempty_of_retract` (`Algebra/CofreeComonoids.lean`);
`Contraction.AtOne.Interface` (`Lists/AtOne/Prog/Interfaces.lean`);
`Contraction.AtOne.CfgSeries` (`Lists/AtOne/Cfg/Product.lean`);
`Contraction.AtOne.sortedCfgSubmonoid` and `Contraction.AtOne.SortedCfgSeries`
(`Lists/AtOne/Cfg/Rules.lean`); `Contraction.AtOne.CalculusCfg`
(`Lists/AtOne/Cfg/Category.lean`); `Contraction.AtOne.Interface.toCfg` and
`Contraction.AtOne.InterfaceCfg` (`Lists/AtOne/Cfg/Interfaces.lean`);
`Contraction.AtOne.KarCfg` (`Lists/AtOne/Cfg/Karoubi.lean`).
-/

namespace Contraction.AtOne

open CategoryTheory

universe u

namespace KarCfg

variable {Sym : Type u} [Infinite Sym]

/-- **Retracts in `Kar(Cfg)`** (Paper III, Theorem 8.7 (3), its first sentence in `Kar(Cfg)`): a
retract of an object of `Kar(Cfg)` with a cofree commutative comonoid has one. -/
theorem nonempty_cofreeCommComon_of_retract {X Y : KarCfg Sym} (D : CofreeCommComon Y)
    (h : Retract X Y) : Nonempty (CofreeCommComon X) :=
  D.nonempty_of_retract h

end KarCfg

end Contraction.AtOne
