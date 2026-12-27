import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Interfaces

/-!
# Morphisms of `Prog` read along any placement

Paper III (Logic) at main 58454a2a, Definition 2.7 (LOG-007): the morphisms `R → S` of `Prog`
between interfaces, read in `Sym` along a placement of the symbols of `R` and of `S`
(`InterfaceProg.toSym`). The proof of Lemma 7.10 (LOG-096) composes morphisms whose interfaces
share the symbol `b`, which the paper reads on relabelled copies; this module reads the morphisms
along any placement, as `Lists/AtOne/Cfg/Placements.lean` does for `Cfg`.

* **Moving the placement** (`InterfaceProg.toSym_trans`): read along `e ∘ i`, a morphism is its
  reading along `i` with the symbols of its literals moved by `e` (`Series.map`). It comes from
  the same law for the morphisms of Prog of the calculus (`CalculusProg.toSym_trans`), by
  `sortSeries_map`.
* **Morphisms from series** (`InterfaceProg.homEquivAt`): read along any placement `i`, the
  morphisms `R → S` are the series that lie on `R* ⊗ S` placed along `i`. `InterfaceProg.ofSym`
  is the morphism of such a series, and `InterfaceProg.toSym_ofSym` reads it back; two morphisms
  with the same reading along one placement are equal (`InterfaceProg.hom_ext_at`).
* **Composition** (`InterfaceProg.toSym_comp_at`): for placements that keep the three interfaces
  apart, the reading of `f ≫ g` is `(f + g)_S`, the execution on the placed symbols of the middle
  interface of the sum of the readings of `f` and `g`; `InterfaceProg.toSym_comp` is the case of
  the placements by the symbols themselves.

Package declarations used: `Logic.Prog.Hom.series`, `Logic.Prog.ports` (from
`ExecutionRules/Category.lean`); `Logic.ExecutionRules.relabel`,
`Logic.ExecutionRules.relabel_relabel`, `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`Series.map` (from `Lists/AtOne/Identity.lean`); `CalculusProg`, `CalculusProg.homEquiv`,
`CalculusProg.homHeads`, `CalculusProg.toSym`, `CalculusProg.toSym_comp`, `sortSeries`,
`sortSeries_map` (from `Lists/AtOne/Prog/Calculus.lean`); `Interface`, `Interface.symbols`,
`Interface.toProg`, `InterfaceProg`, `InterfaceProg.toSym` (from
`Lists/AtOne/Prog/Interfaces.lean`); `SortedSeries`, `SortedSeries.mapHeads`, `sortedSubmonoid`
(from `Lists/AtOne/Prog/Rules.lean`); `Series`, `Series.LiesOn`, `Series.execution` (from
`Lists/AtOne/Series.lean`); `Configuration` (from `Lists/ConfigurationAlgebra/Configuration.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory Contraction.Logic
open Function (Embedding)

universe u

namespace CalculusProg

variable {Sym : Type u}

/-- **Moving a placement along an embedding of the symbols relabels the reading**: read along
`e ∘ i`, a morphism is its reading along `i` with the symbols of its literals moved by `e`. -/
theorem toSym_trans {R S : CalculusProg Sym} (i : R.ports ⊕ S.ports ↪ Sym) (e : Sym ↪ Sym)
    (f : R ⟶ S) : toSym (i.trans e) f = (toSym i f).map e := by
  apply sortSeries.injective
  rw [sortSeries_map]
  unfold toSym
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← ExecutionRules.relabel_relabel]
  rfl

end CalculusProg

namespace InterfaceProg

variable {Sym : Type u}

/-- **Moving a placement along an embedding of the symbols relabels the reading**: read along
`e ∘ i`, a morphism is its reading along `i` with the symbols of its literals moved by `e`. -/
theorem toSym_trans {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym) (e : Sym ↪ Sym)
    (f : R ⟶ S) : toSym (i.trans e) f = (toSym i f).map e :=
  CalculusProg.toSym_trans (R := Interface.toProg R) (S := Interface.toProg S) i e f.hom

/-- **The morphisms `R → S` along any placement** (Paper III at main 58454a2a, Definition 2.7,
LOG-007): read in `Sym` along a placement `i` of the symbols of `R` and of `S`, they are the
series that lie on `R* ⊗ S` placed along `i`. -/
noncomputable def homEquivAt {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym) :
    (R ⟶ S) ≃ {σ : Series Sym //
      σ.LiesOn (CalculusProg.homHeads (R := Interface.toProg R) (S := Interface.toProg S) i)} :=
  InducedCategory.homEquiv.trans
    (CalculusProg.homEquiv (R := Interface.toProg R) (S := Interface.toProg S) i)

/-- `homEquivAt i` sends a morphism to its reading along `i`. -/
theorem homEquivAt_apply {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : R ⟶ S) : (homEquivAt i f).1 = toSym i f :=
  rfl

/-- The morphism of a series that lies on `R* ⊗ S` placed along `i`. -/
noncomputable def ofSym {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (σ : Series Sym)
    (hσ : σ.LiesOn (CalculusProg.homHeads (R := Interface.toProg R) (S := Interface.toProg S) i)) :
    R ⟶ S :=
  (homEquivAt i).symm ⟨σ, hσ⟩

/-- Read along `i`, the morphism of a series is the series. -/
theorem toSym_ofSym {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (σ : Series Sym)
    (hσ : σ.LiesOn (CalculusProg.homHeads (R := Interface.toProg R) (S := Interface.toProg S) i)) :
    toSym i (ofSym i σ hσ) = σ :=
  congrArg Subtype.val ((homEquivAt i).apply_symm_apply ⟨σ, hσ⟩)

/-- Two morphisms with the same reading along one placement are equal. -/
theorem hom_ext_at {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym) {f g : R ⟶ S}
    (h : toSym i f = toSym i g) : f = g :=
  (homEquivAt i).injective (Subtype.ext h)

/-- **The composite is `(f + g)_S`, read along any placements** (Paper III at main 58454a2a,
Definition 2.7, LOG-007): read along `iR` and `iQ`, `f ≫ g` is the execution, on the symbols of
`S` placed along `iS`, of the sum of the readings of `f` and of `g`. -/
theorem toSym_comp_at [DecidableEq Sym] {R S Q : InterfaceProg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (iQ : Q.symbols ↪ Sym) (hRS : ∀ a b, iR a ≠ iS b)
    (hRQ : ∀ a b, iR a ≠ iQ b) (hSQ : ∀ a b, iS a ≠ iQ b) (f : R ⟶ S) (g : S ⟶ Q) :
    toSym (sumElimEmbedding iR iQ hRQ) (f ≫ g) =
      (toSym (sumElimEmbedding iR iS hRS) f + toSym (sumElimEmbedding iS iQ hSQ) g).execution
        (Set.range iS) :=
  CalculusProg.toSym_comp (R := Interface.toProg R) (S := Interface.toProg S)
    (Q := Interface.toProg Q) iR iS iQ hRS hRQ hSQ f.hom g.hom

end InterfaceProg

end Contraction.AtOne
