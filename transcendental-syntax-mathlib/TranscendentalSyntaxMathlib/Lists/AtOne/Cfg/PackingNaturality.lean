import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.OneOutput
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.PackingEmpty

/-!
# The packing commutes with the morphisms with one output

Paper III (Logic) at main c21fa109, Lemma 7.10 (4) (LOG-096): for `f ∈ Prog(S, R)` and
`g ∈ Kc(Q, S)`, `pk_R(f ∘ g) = pk_R(f) ∘ g`, that is `packProg (g ≫ f) = g ≫ packProg f` in
diagrammatic order. It is proved for `R = {a}` with either sign (`CfgCodes.packProg_comp`) and
for `R` empty (`CfgCodes.packEmptyProg_comp`), with `{b}` the interface with the sign `+`, the
interfaces `Q` and `S` without `a` and `b` (without `b` for `R` empty), and `Sym` infinite, the
cases of (1) to (3) in `Lists/AtOne/Cfg/PackingMorphisms.lean` and
`Lists/AtOne/Cfg/PackingEmpty.lean`.

The paper's proof: "`pk_R(f) ∘ g` is in `Kc(Q, {b})` (Lemma 7.7(1)), fixed by `symm(R)`, and
decoded by `dec(R)` to `f ∘ g`, by (3), (1) and associativity. By (3), it is `pk_R(f ∘ g)`."
Here `pk_R(f) ∘ g` has one output by `CalculusCfg.oneOutput_comp`, read along a placement by
`InterfaceCfg.oneOutput_iff`; then `pk_R(f ∘ g) = pk_R(dec(R) ∘ pk_R(f) ∘ g)` by (1), which is
`symm(R) ∘ pk_R(f) ∘ g` by (2), and `pk_R(f) ∘ g` since `symm(R)` fixes `pk_R(f)`.

Package declarations used: `CalculusCfg.OneOutput` (from `Lists/AtOne/Cfg/Injectivity.lean`);
`InterfaceCfg.OneOutput`, `InterfaceCfg.positive`, `InterfaceProg.of` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `CalculusCfg.oneOutput_comp`, `InterfaceCfg.oneOutput_iff`,
`InterfaceProg.oneOutputHoms` (from `Lists/AtOne/Cfg/OneOutput.lean`); `CfgCodes.decEmptyProg`,
`CfgCodes.oneOutput_packEmptyProg`, `CfgCodes.packEmptyProg`,
`CfgCodes.packEmptyProg_comp_decEmptyProg`, `CfgCodes.packEmptyProg_comp_eq_comp_symmEmptyProg`,
`CfgCodes.packEmptyProg_comp_symmEmptyProg`, `CfgCodes.symmEmptyProg` (from
`Lists/AtOne/Cfg/PackingEmpty.lean`); `CfgCodes.decProg`, `CfgCodes.oneOutput_packProg`,
`CfgCodes.packProg`, `CfgCodes.packProg_comp_decProg`, `CfgCodes.packProg_comp_eq_comp_symmProg`,
`CfgCodes.packProg_comp_symmProg`, `CfgCodes.symmProg` (from
`Lists/AtOne/Cfg/PackingMorphisms.lean`); `Interface.single` (from
`Lists/AtOne/Cfg/Placements.lean`); `CalculusProg` (from `Lists/AtOne/Prog/Calculus.lean`);
`Interface`, `Interface.place`, `Interface.symbols`, `Interface.toProg`, `InterfaceProg`,
`InterfaceProg.empty` (from `Lists/AtOne/Prog/Interfaces.lean`); `SortedSeries`, `sortedSubmonoid`
(from `Lists/AtOne/Prog/Rules.lean`); `Series` (from `Lists/AtOne/Series.lean`); `Configuration`
(from `Lists/ConfigurationAlgebra/Configuration.lean`).

Core declarations used: `Sign`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory

universe u

namespace CfgCodes

variable {Sym : Type u} (nil : Sym)

/-- **Lemma 7.10 (4)** (Paper III at main c21fa109, LOG-096), for `R = {a}` with the sign `s`,
`{b}` with the sign `+`, `Q` and `S` with neither `a` nor `b`, and `Sym` infinite: for
`g ∈ Kc(Q, S)`, `pk_R(f ∘ g) = pk_R(f) ∘ g`, that is `packProg (g ≫ f) = g ≫ packProg f` in
diagrammatic order. -/
theorem packProg_comp [Infinite Sym] {Q S : InterfaceProg Sym} {a b : Sym} {s : Sign}
    (hab : a ≠ b) (haQ : Disjoint Q.symbols (Interface.single a s).symbols)
    (hbQ : Disjoint Q.symbols (InterfaceCfg.positive b).symbols)
    (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) (g : Q ⟶ S)
    (hg : InterfaceProg.oneOutputHoms g) (f : S ⟶ InterfaceProg.of (Interface.single a s)) :
    packProg nil b haQ hbQ (g ≫ f) = g ≫ packProg nil b haS hbS f := by
  have hgp : InterfaceCfg.OneOutput (Interface.place _ _ hbQ) (g ≫ packProg nil b haS hbS f) :=
    (InterfaceCfg.oneOutput_iff _ _).2 (CalculusCfg.oneOutput_comp hg
      ((InterfaceCfg.oneOutput_iff _ _).1 (oneOutput_packProg nil haS hbS f)))
  calc packProg nil b haQ hbQ (g ≫ f)
      = packProg nil b haQ hbQ ((g ≫ packProg nil b haS hbS f) ≫ decProg nil b a s hab) := by
        rw [Category.assoc, packProg_comp_decProg nil hab haS hbS f]
    _ = (g ≫ packProg nil b haS hbS f) ≫ symmProg nil b :=
        packProg_comp_eq_comp_symmProg nil hab haQ hbQ _ hgp
    _ = g ≫ packProg nil b haS hbS f := by
        rw [Category.assoc, packProg_comp_symmProg nil hab haS hbS f]

/-- **Lemma 7.10 (4)** (Paper III at main c21fa109, LOG-096), for `R` empty, `{b}` with the
sign `+`, `Q` and `S` without `b`, and `Sym` infinite: for `g ∈ Kc(Q, S)`,
`pk_∅(f ∘ g) = pk_∅(f) ∘ g`, that is `packEmptyProg (g ≫ f) = g ≫ packEmptyProg f` in
diagrammatic order. -/
theorem packEmptyProg_comp [Infinite Sym] {Q S : InterfaceProg Sym} {b : Sym}
    (hbQ : Disjoint Q.symbols (InterfaceCfg.positive b).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) (g : Q ⟶ S)
    (hg : InterfaceProg.oneOutputHoms g) (f : S ⟶ InterfaceProg.empty) :
    packEmptyProg nil b hbQ (g ≫ f) = g ≫ packEmptyProg nil b hbS f := by
  have hgp : InterfaceCfg.OneOutput (Interface.place _ _ hbQ)
      (g ≫ packEmptyProg nil b hbS f) :=
    (InterfaceCfg.oneOutput_iff _ _).2 (CalculusCfg.oneOutput_comp hg
      ((InterfaceCfg.oneOutput_iff _ _).1 (oneOutput_packEmptyProg nil hbS f)))
  calc packEmptyProg nil b hbQ (g ≫ f)
      = packEmptyProg nil b hbQ ((g ≫ packEmptyProg nil b hbS f) ≫ decEmptyProg nil b) := by
        rw [Category.assoc, packEmptyProg_comp_decEmptyProg]
    _ = (g ≫ packEmptyProg nil b hbS f) ≫ symmEmptyProg nil b :=
        packEmptyProg_comp_eq_comp_symmEmptyProg nil hbQ _ hgp
    _ = g ≫ packEmptyProg nil b hbS f := by
        rw [Category.assoc, packEmptyProg_comp_symmEmptyProg]

end CfgCodes

end Contraction.AtOne
