import TranscendentalSyntaxMathlib.Algebra.CofreeComonoids
import TranscendentalSyntaxMathlib.Algebra.FreeExponential
import TranscendentalSyntaxMathlib.Algebra.KaroubiCofree
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Encoders
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Karoubi
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.OneOutputExponentials

/-!
# Cofree commutative comonoids in Kar(Cfg)

Paper III (Logic) at main 63647c06, Theorem 8.7 (LOG-132) (2) and (3) and Corollary 8.8
(LOG-451) in `Kar(Cfg)`, for `Sym` infinite, by Steps 7 (c) and 8 of the proof of Theorem 8.7.
In diagrammatic order, `f ≫ g` is the paper's `g ∘ f`.

* **Retracts** (`KarCfg.nonempty_cofreeCommComon_of_retract`): `Kar(Cfg)` is symmetric monoidal
  (`KarCfg.symmetricCategory`) and its idempotents split, as in every Karoubi envelope (Mathlib's
  `Karoubi`), so the first sentence of (3), proved for every braided monoidal category in which
  idempotents split (`CofreeCommComon.nonempty_of_retract`), holds in `Kar(Cfg)`: a retract of
  an object of `Kar(Cfg)` with a cofree commutative comonoid has one.
* **The codes are morphisms of `Kar(Cfg)`** (Step 7 (c)): for `R = {a}` with either sign and
  `a ≠ b`, and for `R` empty, each configuration of `enc(R)` and of `adec(R)` has exactly one
  literal on `b` (`CfgCodes.literalCount_encFamily`, `CfgCodes.literalCount_adecFamily`), so
  `χ_1 ∘ enc(R) = enc(R)` and `adec(R) ∘ χ_1 = adec(R)` (`CfgCodes.encSingle_comp_chiOne`,
  `CfgCodes.chiOne_comp_adecSingle`, `CfgCodes.encEmpty_comp_chiOne`,
  `CfgCodes.chiOne_comp_adecEmpty`). For `adec(R)` this uses
  `InterfaceCfg.chiOne_comp_eq_self_of`, which reads `g ∘ χ_1` as
  `InterfaceCfg.comp_chiOne_eq_self_iff` reads `χ_1 ∘ h`. So `enc(R) : R → ({b}, χ_1)` and
  `adec(R) : ({b}, χ_1) → R` are morphisms of `Kar(Cfg)`, with `{b}` the interface with the
  sign `+` (`KarCfg.codeObj`, `KarCfg.encSingleHom`, `KarCfg.adecSingleHom`,
  `KarCfg.encEmptyHom`, `KarCfg.adecEmptyHom`).
* **The second sentence of (2) on the objects over at most one symbol**
  (`KarCfg.retractOfAtMostOne`): an object `(R, φ)` with at most one symbol in `R`
  (`KarCfg.AtMostOneSymbol`) is a retract of `({b}, χ_1)` for every symbol `b` not in `R`, with
  `lst() := nil` for any symbol `nil`: `(R, φ)` is a retract of `R` through `φ` both ways
  (`KarCfg.decompRetract`), and `R`, which is `∅` or `{a}` with the sign of `a`
  (`InterfaceCfg.eq_empty_of_symbols`, `InterfaceCfg.eq_single_of_symbols`), one of
  `({b}, χ_1)` through `enc(R)` and `adec(R)`, as `adec(R) ∘ enc(R) = id_R`
  (`KarCfg.retractSingle`, `KarCfg.retractEmpty`).
* **The renaming isomorphisms** (`InterfaceCfg.wiresIso`, `KarCfg.oneLiteralIso`,
  `KarCfg.codeIso`): the wires of a relabelling of the symbols that keeps the signs commute with
  `χ_1` (`InterfaceCfg.chiOne_comp_wiresIso_hom`), as read in `Prog` both composites are the
  wires (`CalculusCfg.homEquiv_comp_wires`, `CalculusCfg.homEquiv_wires_comp`,
  `CalculusCfg.homEquiv_symm_id_comp_wires`); so `(χ_1 ≫ w, χ_1 ≫ w⁻¹)` is an isomorphism of
  `Kar(Cfg)` (`KaroubiCofree.isoOfComm`), and `({b}, χ_1) ≅ ({b'}, χ_1)` for any two symbols
  (`InterfaceCfg.positiveRelabelling`). Hence the second sentence of (2) on those objects for
  every symbol `b` (`KarCfg.retractCode`), through the code symbol of `(R, φ)`.
* **The second sentence of (3) on those objects** (`KarCfg.cofree`): a chosen cofree commutative
  comonoid on `(R, φ)`, split out of the one on `({b}, χ_1)` of (1) (`KarCfg.cofreeOneLiteral`)
  by Step 8, with the canonical splitting in `Kar(Cfg)` (`CofreeCommComon.ofRetractKaroubi`),
  for a symbol `b` not in `R` (`KarCfg.codeSymbol`, `KarCfg.codeSymbol_notMem`), also used as
  `nil`.
* **Corollary 8.8 on those objects**: the unit lies over no symbol and `!(R, φ)` over `{b}`
  (`KarCfg.atMostOneSymbol_unit`, `KarCfg.atMostOneSymbol_cofree`), so the constructions and
  laws of `Algebra/FreeExponential.lean` apply on these objects with the comonoids of
  `KarCfg.cofree`; in particular `(!, d, dig)` is a comonad on their full subcategory
  (`KarCfg.expFunctor`, `KarCfg.expComonad`).

Not here: the second sentences of (2) and (3) for interfaces with two symbols or more, which
`Lists/AtOne/Cfg/CodeRetracts.lean` proves on every object, with the comonad on all of
`Kar(Cfg)`; the comonoids of (4) and (5); and, in Corollary 8.8, `m` and
`u^♯ = e^{enc(R) ∘ u}`.

Package declarations used: `CofreeCommComon`, `CofreeCommComon.X`, `CofreeCommComon.der`,
`CofreeCommComon.nonempty_of_retract` (from `Algebra/CofreeComonoids.lean`); `CofreeCommComon.dig`,
`CofreeCommComon.dig_der`, `CofreeCommComon.dig_dig`, `CofreeCommComon.dig_map_der`,
`CofreeCommComon.map`, `CofreeCommComon.map_comp`, `CofreeCommComon.map_der`,
`CofreeCommComon.map_dig`, `CofreeCommComon.map_id` (from `Algebra/FreeExponential.lean`);
`CofreeCommComon.ofRetractKaroubi`, `KaroubiCofree.isoOfComm` (from `Algebra/KaroubiCofree.lean`);
the field `Logic.Prog.Hom.series`, `Logic.Prog.Relabelling`, `Logic.Prog.comp_wires_series`,
`Logic.Prog.hom_ext`, `Logic.Prog.wires`, `Logic.Prog.wires_comp_series` (from
`ExecutionRules/Category.lean`); `Logic.Prog.wiresIso` (from `ExecutionRules/Monoidal.lean`);
`Logic.sumElimEmbedding`, `Logic.sumElimEmbedding_apply` (from `ExecutionRules/Rules.lean`);
`CalculusCfg.homEquiv`, `CalculusProg.relabellingToCfg`, `CalculusProg.toCfg` (from
`Lists/AtOne/Cfg/Category.lean`); `CfgCodes.eq_of_single_ne_zero`,
`CfgCodes.eq_of_smul_single_ne_zero` (from `Lists/AtOne/Cfg/Codes.lean`); `KarCfg.cofreeOneLiteral`,
`KarCfg.ofInterface` (from `Lists/AtOne/Cfg/CofreeOneLiteral.lean`); `CfgCodes.adecEmpty`,
`CfgCodes.adecFamily`, `CfgCodes.adecSingle`, `CfgCodes.disjoint_single_positive`,
`CfgCodes.encEmpty`, `CfgCodes.encEmpty_comp_adecEmpty`, `CfgCodes.encFamily`, `CfgCodes.encSingle`,
`CfgCodes.encSingle_comp_adecSingle`, `CfgCodes.toSym_adecEmpty`, `CfgCodes.toSym_adecSingle`,
`CfgCodes.toSym_encEmpty`, `CfgCodes.toSym_encSingle` (from `Lists/AtOne/Cfg/Encoders.lean`);
`InterfaceCfg`, `InterfaceCfg.empty`, `InterfaceCfg.of`, `InterfaceCfg.positive`,
`InterfaceCfg.toSym`, `InterfaceCfg.toSym_injective` (from `Lists/AtOne/Cfg/Interfaces.lean`);
`KarCfg` (from `Lists/AtOne/Cfg/Karoubi.lean`); `CfgSeries.literalCountPartOn_of_supportedOn`,
`InterfaceCfg.chiOne`, `InterfaceCfg.toSym_chiOne_comp`, `KarCfg.oneLiteral` (from
`Lists/AtOne/Cfg/OneLiteral.lean`); `InterfaceCfg.comp_chiOne_eq_self_iff` (from
`Lists/AtOne/Cfg/OneOutputExponentials.lean`); `Interface.single`, `Interface.sum_single_symbols`
(from `Lists/AtOne/Cfg/Placements.lean`); `CfgSeries.exists_of_tsum_ne_zero` (from
`Lists/AtOne/Cfg/Product.lean`); `SortedCfgSeries.toSorted`, `SortedCfgSeries.toSorted_mapHeads`
(from `Lists/AtOne/Cfg/Rules.lean`); `InterfaceCfg.toSym_congr`, `InterfaceCfg.toSym_eq_relabel`
(from `Lists/AtOne/Cfg/TensorPlacements.lean`); `Configuration.ofFamily_sum_elim_eq` (from
`Lists/AtOne/Cfg/Wires.lean`); `CalculusProg` (from `Lists/AtOne/Prog/Calculus.lean`); `Interface`,
`Interface.disjoint_empty_left`, `Interface.disjoint_empty_right`,
`Interface.exists_embedding_avoid`, `Interface.place`, the field `Interface.sign`, the field
`Interface.symbols`, `Interface.toProg` (from `Lists/AtOne/Prog/Interfaces.lean`);
`Configuration.literalCount`, `Configuration.literalCount_ofMultiset`, `countAt`,
`countAt_singleton` (from `Lists/AtOne/Series.lean`); `Configuration.ofFamily` (from
`Lists/ConfigurationAlgebra/Configuration.lean`).

Core declarations used: `Item.literal`, `Sign`, `Sign.pos`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Idempotents
open Contraction.Logic

universe u

namespace CalculusCfg

variable {Γ : Type u} {R S Q : CalculusProg Γ}

/-- **Wires last, read in `Prog`**: a morphism of `Cfg` followed by the wires of a relabelling is,
read in `Prog`, the morphism read in `Prog` followed by the same wires, as both relabel. -/
theorem homEquiv_comp_wires (f : R.toCfg ⟶ S.toCfg) (e : Prog.Relabelling S Q) :
    homEquiv R Q (f ≫ Prog.wires (CalculusProg.relabellingToCfg e)) =
      homEquiv R S f ≫ Prog.wires e := by
  apply Prog.hom_ext
  show SortedCfgSeries.toSorted (f ≫ Prog.wires (CalculusProg.relabellingToCfg e)).series = _
  rw [Prog.comp_wires_series, Prog.comp_wires_series]
  exact SortedCfgSeries.toSorted_mapHeads _ f.series

/-- **Wires first, read in `Prog`**: the wires of a relabelling followed by a morphism of `Cfg`
are, read in `Prog`, the same wires followed by the morphism read in `Prog`. -/
theorem homEquiv_wires_comp (e : Prog.Relabelling R S) (f : S.toCfg ⟶ Q.toCfg) :
    homEquiv R Q (Prog.wires (CalculusProg.relabellingToCfg e) ≫ f) =
      Prog.wires e ≫ homEquiv S Q f := by
  apply Prog.hom_ext
  show SortedCfgSeries.toSorted (Prog.wires (CalculusProg.relabellingToCfg e) ≫ f).series = _
  rw [Prog.wires_comp_series, Prog.wires_comp_series]
  exact SortedCfgSeries.toSorted_mapHeads _ f.series

/-- **The identity of `Prog`, read in `Cfg`, commutes with wires**: read in `Prog`, both
composites are the wires of the relabelling. -/
theorem homEquiv_symm_id_comp_wires (e : Prog.Relabelling R S) :
    (homEquiv R R).symm (𝟙 R) ≫ Prog.wires (CalculusProg.relabellingToCfg e) =
      Prog.wires (CalculusProg.relabellingToCfg e) ≫ (homEquiv S S).symm (𝟙 S) :=
  (homEquiv R S).injective (by
    rw [homEquiv_comp_wires, homEquiv_wires_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.id_comp, Category.comp_id])

end CalculusCfg

namespace InterfaceCfg

variable {Sym : Type u}

/-- **The renaming isomorphism** of two interfaces along a relabelling of their symbols that keeps
the signs: the wires of the relabelling, read in `Cfg`. -/
noncomputable def wiresIso {R S : InterfaceCfg Sym}
    (e : Prog.Relabelling (Interface.toProg R) (Interface.toProg S)) : R ≅ S :=
  InducedCategory.isoMk (Prog.wiresIso (CalculusProg.relabellingToCfg e))

/-- **`χ_1` commutes with the renaming isomorphisms**: `χ_1` is the identity of `Prog` read in
`Cfg` (`CalculusCfg.homEquiv_symm_id_comp_wires`). -/
theorem chiOne_comp_wiresIso_hom {R S : InterfaceCfg Sym}
    (e : Prog.Relabelling (Interface.toProg R) (Interface.toProg S)) :
    chiOne R ≫ (wiresIso e).hom = (wiresIso e).hom ≫ chiOne S :=
  InducedCategory.hom_ext (CalculusCfg.homEquiv_symm_id_comp_wires e)

/-- **The relabelling of `{b}` onto `{b'}`**, both with the sign `+`. -/
def positiveRelabelling (b b' : Sym) :
    Prog.Relabelling (Interface.toProg (positive b)) (Interface.toProg (positive b')) :=
  ⟨⟨fun _ => ⟨b', Finset.mem_singleton_self b'⟩, fun _ => ⟨b, Finset.mem_singleton_self b⟩,
    fun x => Subtype.ext (Finset.mem_singleton.1 x.2).symm,
    fun x => Subtype.ext (Finset.mem_singleton.1 x.2).symm⟩, fun _ => rfl⟩

/-- **`χ_1` first keeps a morphism with one literal on its domain** (Paper III, Section 8, the
paragraph before Theorem 8.7): if each configuration of `g : R → Y`, read along a placement `i`,
has exactly one literal on the place of `R`, then `g ∘ χ_1 = g`. -/
theorem chiOne_comp_eq_self_of [DecidableEq Sym] [Infinite Sym] {R Y : InterfaceCfg Sym}
    (i : R.symbols ⊕ Y.symbols ↪ Sym) (g : R ⟶ Y)
    (H : ∀ K, toSym i g K ≠ 0 → ∑ a, K.literalCount (i (Sum.inl a)) = 1) :
    chiOne R ≫ g = g := by
  obtain ⟨m, hm⟩ : ∃ m : R.symbols ↪ Sym, ∀ a, m a = i (Sum.inl a) :=
    ⟨Function.Embedding.inl.trans i, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Y.symbols ↪ Sym, ∀ b, k b = i (Sum.inr b) :=
    ⟨Function.Embedding.inr.trans i, fun _ => rfl⟩
  have hmk : ∀ a b, m a ≠ k b := fun a b e =>
    Sum.inl_ne_inr (i.injective ((hm a).symm.trans (e.trans (hk b))))
  obtain ⟨c, hc⟩ := Interface.exists_embedding_avoid R.symbols (Finset.univ.map i)
  have hci : ∀ x a, i x ≠ c a := fun x a e =>
    hc a (Finset.mem_map.2 ⟨x, Finset.mem_univ x, e⟩)
  have hck : ∀ a b, c a ≠ k b := fun a b e => hci (Sum.inr b) a (by rw [← hk]; exact e.symm)
  have hcm : ∀ a b, c a ≠ m b := fun a b e => hci (Sum.inl b) a (by rw [← hm]; exact e.symm)
  have hi : toSym i g = toSym (sumElimEmbedding m k hmk) g :=
    toSym_congr (by rintro (a | b); exacts [(hm a).symm, (hk b).symm]) g
  rw [hi] at H
  simp only [← hm] at H
  apply toSym_injective (sumElimEmbedding c k hck)
  rw [toSym_chiOne_comp c m k hcm hck hmk g,
    CfgSeries.literalCountPartOn_of_supportedOn (m := m) (n := 1) H]
  refine (toSym_eq_relabel _ (fun x => ?_) g).symm
  rcases x with a | b
  · simp only [sumElimEmbedding_apply, Sum.elim_inl]
    exact (m.injective.extend_apply c id a).symm
  · simp only [sumElimEmbedding_apply, Sum.elim_inr]
    exact (Function.extend_apply' (f := m) c id (k b) fun ⟨a, ha⟩ => hmk a b ha).symm

/-- An interface with no symbol is the empty interface. -/
theorem eq_empty_of_symbols {R : InterfaceCfg Sym} (h : R.symbols = ∅) :
    R = InterfaceCfg.empty := by
  obtain ⟨S, sg⟩ := R
  dsimp only at h
  subst h
  show (⟨∅, sg⟩ : Interface Sym) = ⟨∅, _⟩
  congr 1
  funext x
  exact absurd x.2 (Finset.notMem_empty _)

/-- An interface whose one symbol is `a` is `{a}` with the sign of `a`. -/
theorem eq_single_of_symbols {R : InterfaceCfg Sym} {a : Sym} (h : R.symbols = {a}) :
    R = InterfaceCfg.of
      (Interface.single a (R.sign ⟨a, by rw [h]; exact Finset.mem_singleton_self a⟩)) := by
  obtain ⟨S, sg⟩ := R
  dsimp only at h
  subst h
  show (⟨{a}, sg⟩ : Interface Sym) = ⟨{a}, fun _ => sg _⟩
  congr 1
  funext x
  exact congrArg sg (Subtype.ext (Finset.mem_singleton.1 x.2))

end InterfaceCfg

namespace CfgCodes

variable {Sym : Type u} (nil : Sym)

/-- Each clause of the encoder of `{a}` has exactly one literal on `b`, for `a ≠ b`. -/
theorem literalCount_encFamily [DecidableEq Sym] {b a : Sym} (s : Sign) (hab : a ≠ b) {n : ℕ}
    (v : Fin n → ℕ) : (Configuration.ofFamily (encFamily nil b a s v)).literalCount b = 1 := by
  rw [encFamily, Configuration.ofFamily_sum_elim_eq, Configuration.literalCount_ofMultiset,
    Multiset.countP_add, Multiset.countP_eq_zero.2, zero_add]
  · refine (Multiset.countP_eq_card.2 fun x hx => ?_).trans ?_
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      simp
    · simp
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    simp [hab]

/-- Each clause of the averaged decoder of `{a}` has exactly one literal on `b`, for `a ≠ b`. -/
theorem literalCount_adecFamily [DecidableEq Sym] {b a : Sym} (s : Sign) (hab : a ≠ b) {n : ℕ}
    (v : Fin n → ℕ) : (Configuration.ofFamily (adecFamily nil b a s v)).literalCount b = 1 := by
  rw [adecFamily, Configuration.ofFamily_sum_elim_eq, Configuration.literalCount_ofMultiset,
    Multiset.countP_add, Multiset.countP_eq_zero.2, zero_add]
  · refine (Multiset.countP_eq_card.2 fun x hx => ?_).trans ?_
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      simp
    · simp
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    simp [hab]

/-- **`χ_1 ∘ enc(R) = enc(R)`** for `R = {a}` and `a ≠ b` (Paper III, the proof of
Theorem 8.7, Step 7 (c)): each configuration of `enc(R)` has exactly one literal on `b`. -/
theorem encSingle_comp_chiOne [Infinite Sym] (b a : Sym) (s : Sign) (hab : a ≠ b) :
    encSingle nil b a s hab ≫ InterfaceCfg.chiOne _ = encSingle nil b a s hab := by
  classical
  refine (InterfaceCfg.comp_chiOne_eq_self_iff
    (Interface.place _ _ (disjoint_single_positive hab)) _).2 fun K hK => ?_
  rw [toSym_encSingle] at hK
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hK
  rw [eq_of_single_ne_zero hn]
  exact (Interface.sum_single_symbols b .pos _).trans (literalCount_encFamily nil s hab _)

/-- **`adec(R) ∘ χ_1 = adec(R)`** for `R = {a}` and `a ≠ b` (Step 7 (c)): each configuration
of `adec(R)` has exactly one literal on `b`. -/
theorem chiOne_comp_adecSingle [Infinite Sym] (b a : Sym) (s : Sign) (hab : a ≠ b) :
    InterfaceCfg.chiOne _ ≫ adecSingle nil b a s hab = adecSingle nil b a s hab := by
  classical
  refine InterfaceCfg.chiOne_comp_eq_self_of
    (Interface.place _ _ (disjoint_single_positive hab).symm) _ fun K hK => ?_
  rw [toSym_adecSingle] at hK
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hK
  rw [eq_of_smul_single_ne_zero hn]
  exact (Interface.sum_single_symbols b .pos _).trans (literalCount_adecFamily nil s hab _)

/-- **`χ_1 ∘ enc(∅) = enc(∅)`** (Step 7 (c)): `enc(∅) = [b⁺(nil)]` has one literal on `b`. -/
theorem encEmpty_comp_chiOne [Infinite Sym] (b : Sym) :
    encEmpty nil b ≫ InterfaceCfg.chiOne _ = encEmpty nil b := by
  classical
  refine (InterfaceCfg.comp_chiOne_eq_self_iff
    (Interface.place _ _ (Interface.disjoint_empty_left (InterfaceCfg.positive b))) _).2
    fun K hK => ?_
  rw [toSym_encEmpty] at hK
  rw [eq_of_single_ne_zero hK]
  refine (Interface.sum_single_symbols b .pos _).trans ?_
  show countAt b [.literal _] = 1
  simp [countAt_singleton]

/-- **`adec(∅) ∘ χ_1 = adec(∅)`** (Step 7 (c)): `adec(∅) = [b⁻(nil)]` has one literal on `b`. -/
theorem chiOne_comp_adecEmpty [Infinite Sym] (b : Sym) :
    InterfaceCfg.chiOne _ ≫ adecEmpty nil b = adecEmpty nil b := by
  classical
  refine InterfaceCfg.chiOne_comp_eq_self_of
    (Interface.place _ _ (Interface.disjoint_empty_right (InterfaceCfg.positive b))) _
    fun K hK => ?_
  rw [toSym_adecEmpty] at hK
  rw [eq_of_single_ne_zero hK]
  refine (Interface.sum_single_symbols b .pos _).trans ?_
  show countAt b [.literal _] = 1
  simp [countAt_singleton]

end CfgCodes

namespace KarCfg

variable {Sym : Type u} [Infinite Sym]

/-- **Retracts in `Kar(Cfg)`** (Paper III, Theorem 8.7 (3), its first sentence in `Kar(Cfg)`): a
retract of an object of `Kar(Cfg)` with a cofree commutative comonoid has one. -/
theorem nonempty_cofreeCommComon_of_retract {X Y : KarCfg Sym} (D : CofreeCommComon Y)
    (h : Retract X Y) : Nonempty (CofreeCommComon X) :=
  D.nonempty_of_retract h

/-- **`({b}, χ_1)`**, with `{b}` the interface with the sign `+` (Theorem 8.7 (2)). -/
noncomputable abbrev codeObj (b : Sym) : KarCfg Sym :=
  oneLiteral (InterfaceCfg.of (InterfaceCfg.positive b))

/-- **`enc(R) : (R, id_R) → ({b}, χ_1)`** for `R = {a}` and `a ≠ b`, a morphism of `Kar(Cfg)`
(the proof of Theorem 8.7, Step 7 (c)). -/
noncomputable def encSingleHom (nil b a : Sym) (s : Sign) (hab : a ≠ b) :
    ofInterface (InterfaceCfg.of (Interface.single a s)) ⟶ codeObj b :=
  ⟨CfgCodes.encSingle nil b a s hab,
    (Category.id_comp _).trans (CfgCodes.encSingle_comp_chiOne nil b a s hab)⟩

/-- **`adec(R) : ({b}, χ_1) → (R, id_R)`** for `R = {a}` and `a ≠ b`, a morphism of `Kar(Cfg)`
(Step 7 (c)). -/
noncomputable def adecSingleHom (nil b a : Sym) (s : Sign) (hab : a ≠ b) :
    codeObj b ⟶ ofInterface (InterfaceCfg.of (Interface.single a s)) :=
  ⟨CfgCodes.adecSingle nil b a s hab,
    ((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans
      (CfgCodes.chiOne_comp_adecSingle nil b a s hab)⟩

/-- **`enc(∅) : (∅, id_∅) → ({b}, χ_1)`**, a morphism of `Kar(Cfg)` (Step 7 (c)). -/
noncomputable def encEmptyHom (nil b : Sym) : ofInterface InterfaceCfg.empty ⟶ codeObj b :=
  ⟨CfgCodes.encEmpty nil b, (Category.id_comp _).trans (CfgCodes.encEmpty_comp_chiOne nil b)⟩

/-- **`adec(∅) : ({b}, χ_1) → (∅, id_∅)`**, a morphism of `Kar(Cfg)` (Step 7 (c)). -/
noncomputable def adecEmptyHom (nil b : Sym) : codeObj b ⟶ ofInterface InterfaceCfg.empty :=
  ⟨CfgCodes.adecEmpty nil b, ((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans
    (CfgCodes.chiOne_comp_adecEmpty nil b)⟩

/-- **`(R, φ)` is a retract of `(R, id_R)`**, through `φ` both ways (Step 7 (c)). -/
noncomputable def decompRetract (P : KarCfg Sym) : Retract P (ofInterface P.X) :=
  ⟨Karoubi.decompId_i P, Karoubi.decompId_p P, (Karoubi.decompId P).symm⟩

/-- **An object over `R = {a}` is a retract of `({b}, χ_1)`** for `a ≠ b` (Theorem 8.7 (2),
second sentence; Step 7 (c)): through `enc(R) ∘ φ` and `φ ∘ adec(R)`, as
`adec(R) ∘ enc(R) = id_R` (`CfgCodes.encSingle_comp_adecSingle`). -/
noncomputable def retractSingle (nil b a : Sym) (s : Sign) (hab : a ≠ b) (P : KarCfg Sym)
    (hP : P.X = InterfaceCfg.of (Interface.single a s)) : Retract P (codeObj b) :=
  ((decompRetract P).trans (Retract.ofIso ((toKaroubi _).mapIso (eqToIso hP)))).trans
    ⟨encSingleHom nil b a s hab, adecSingleHom nil b a s hab,
      Karoubi.hom_ext _ _ (CfgCodes.encSingle_comp_adecSingle nil b a s hab)⟩

/-- **An object over `∅` is a retract of `({b}, χ_1)`** (Theorem 8.7 (2), second sentence;
Step 7 (c)): through `enc(∅) ∘ φ` and `φ ∘ adec(∅)`, as `adec(∅) ∘ enc(∅) = id_∅`
(`CfgCodes.encEmpty_comp_adecEmpty`). -/
noncomputable def retractEmpty (nil b : Sym) (P : KarCfg Sym) (hP : P.X = InterfaceCfg.empty) :
    Retract P (codeObj b) :=
  ((decompRetract P).trans (Retract.ofIso ((toKaroubi _).mapIso (eqToIso hP)))).trans
    ⟨encEmptyHom nil b, adecEmptyHom nil b,
      Karoubi.hom_ext _ _ (CfgCodes.encEmpty_comp_adecEmpty nil b)⟩

/-- **The objects over interfaces with at most one symbol.** -/
def AtMostOneSymbol (P : KarCfg Sym) : Prop :=
  P.X.symbols.card ≤ 1

open Classical in
/-- **Theorem 8.7 (2), second sentence, on the objects over at most one symbol** (Step 7 (c)):
such an object `(R, φ)` is a retract of `({b}, χ_1)` for every symbol `b` not in `R`, through
`enc(R) ∘ φ` and `φ ∘ adec(R)`, with `lst() := nil`. -/
noncomputable def retractOfAtMostOne (nil b : Sym) (P : KarCfg Sym) (hP : P.AtMostOneSymbol)
    (hb : b ∉ P.X.symbols) : Retract P (codeObj b) :=
  if h : P.X.symbols = ∅ then retractEmpty nil b P (InterfaceCfg.eq_empty_of_symbols h)
  else
    have ha : ∃ a, P.X.symbols = {a} := by
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 h
      exact ⟨a, Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx =>
        Finset.card_le_one.1 hP x hx a ha⟩⟩
    retractSingle nil b ha.choose _
      (fun e => hb (e ▸ (Finset.eq_singleton_iff_unique_mem.1 ha.choose_spec).1))
      P (InterfaceCfg.eq_single_of_symbols ha.choose_spec)

/-- **The code symbol of an object**: a symbol that is not among those of its interface, which
exists as `Sym` is infinite. -/
noncomputable def codeSymbol (P : KarCfg Sym) : Sym :=
  (Infinite.exists_notMem_finset P.X.symbols).choose

/-- The code symbol of an object is not among its symbols. -/
theorem codeSymbol_notMem (P : KarCfg Sym) : codeSymbol P ∉ P.X.symbols :=
  (Infinite.exists_notMem_finset P.X.symbols).choose_spec

/-- **The renaming isomorphism of `(R, χ_1)`**: `(χ_1 ≫ w, χ_1 ≫ w⁻¹)` for the wires `w` of a
relabelling of the symbols that keeps the signs (`InterfaceCfg.chiOne_comp_wiresIso_hom`). -/
noncomputable def oneLiteralIso {R S : InterfaceCfg Sym}
    (e : Prog.Relabelling (Interface.toProg R) (Interface.toProg S)) :
    oneLiteral R ≅ oneLiteral S :=
  KaroubiCofree.isoOfComm (InterfaceCfg.wiresIso e) (InterfaceCfg.chiOne_comp_wiresIso_hom e)

/-- **`({b}, χ_1) ≅ ({b'}, χ_1)`**: the renaming isomorphism of the code objects. -/
noncomputable def codeIso (b b' : Sym) : codeObj b ≅ codeObj b' :=
  oneLiteralIso (InterfaceCfg.positiveRelabelling b b')

/-- **Theorem 8.7 (2), second sentence, on the objects over at most one symbol, for every
symbol `b`** (Step 7 (c)): an object `(R, φ)` with at most one symbol in `R` is a retract of
`({b'}, χ_1)` for its code symbol `b'` (`KarCfg.retractOfAtMostOne`), so of `({b}, χ_1)` through
the renaming isomorphism; `b` may be the symbol of `R`. -/
noncomputable def retractCode (nil b : Sym) (P : KarCfg Sym) (hP : P.AtMostOneSymbol) :
    Retract P (codeObj b) :=
  (retractOfAtMostOne nil (codeSymbol P) P hP (codeSymbol_notMem P)).trans
    (Retract.ofIso (codeIso (codeSymbol P) b))

/-- **Theorem 8.7 (3), second sentence, on the objects over at most one symbol**: the cofree
commutative comonoid on `(R, φ)`, split out of the one on `({b}, χ_1)`
(`KarCfg.cofreeOneLiteral`, Theorem 8.7 (1)) as in Step 8, by the canonical splitting of
`q := (enc(R) ∘ φ ∘ adec(R) ∘ χ_1)^♯` (`CofreeCommComon.ofRetractKaroubi`), with `b` the code
symbol of `(R, φ)` and `lst() := b`. -/
noncomputable def cofree (P : KarCfg Sym) (hP : P.AtMostOneSymbol) : CofreeCommComon P :=
  (cofreeOneLiteral _).ofRetractKaroubi
    (retractOfAtMostOne (codeSymbol P) (codeSymbol P) P hP (codeSymbol_notMem P))

/-- **`!(R, φ)` lies over `{b}`**, one symbol: the objects over at most one symbol are closed
under `!` (Corollary 8.8). -/
theorem atMostOneSymbol_cofree (P : KarCfg Sym) (hP : P.AtMostOneSymbol) :
    (cofree P hP).X.AtMostOneSymbol := by
  show ({codeSymbol P} : Finset Sym).card ≤ 1
  rw [Finset.card_singleton]

/-- **The unit `I = (∅, id_∅)` lies over no symbol** (Corollary 8.8). -/
theorem atMostOneSymbol_unit : (𝟙_ (KarCfg Sym)).AtMostOneSymbol := by
  show (∅ : Finset Sym).card ≤ 1
  rw [Finset.card_empty]
  exact Nat.zero_le 1

/-- **`!` on the objects over at most one symbol** (Corollary 8.8): `(R, φ) ↦ !(R, φ)` and
`g ↦ !g := (g ∘ d)^♯` (`CofreeCommComon.map`), with the comonoids of `KarCfg.cofree`. -/
@[simps]
noncomputable def expFunctor :
    ObjectProperty.FullSubcategory (AtMostOneSymbol (Sym := Sym)) ⥤
      ObjectProperty.FullSubcategory (AtMostOneSymbol (Sym := Sym)) where
  obj P := ⟨(cofree P.obj P.property).X, atMostOneSymbol_cofree P.obj P.property⟩
  map {P Q} g :=
    ObjectProperty.homMk ((cofree P.obj P.property).map (cofree Q.obj Q.property) g.hom)
  map_id P := ObjectProperty.hom_ext _ (cofree P.obj P.property).map_id
  map_comp {P Q W} f g := ObjectProperty.hom_ext _
    ((cofree P.obj P.property).map_comp (cofree Q.obj Q.property) (cofree W.obj W.property)
      f.hom g.hom).symm

/-- **The free exponential is a comonad on the objects over at most one symbol**
(Corollary 8.8): `(!, d, dig)`, with `dig := id^♯` (`CofreeCommComon.dig`) and the comonoids of
`KarCfg.cofree`, by the laws that give `CofreeCommComon.comonad`. -/
noncomputable def expComonad :
    Comonad (ObjectProperty.FullSubcategory (AtMostOneSymbol (Sym := Sym))) where
  toFunctor := expFunctor
  ε :=
    { app P := ObjectProperty.homMk (cofree P.obj P.property).der
      naturality P Q g := ObjectProperty.hom_ext _
        ((cofree P.obj P.property).map_der (cofree Q.obj Q.property) g.hom) }
  δ :=
    { app P := ObjectProperty.homMk
        ((cofree P.obj P.property).dig (cofree _ (atMostOneSymbol_cofree P.obj P.property)))
      naturality P Q g := ObjectProperty.hom_ext _
        ((cofree P.obj P.property).map_dig (cofree Q.obj Q.property)
          (cofree _ (atMostOneSymbol_cofree P.obj P.property))
          (cofree _ (atMostOneSymbol_cofree Q.obj Q.property)) g.hom) }
  coassoc P := ObjectProperty.hom_ext _
    ((cofree P.obj P.property).dig_dig (cofree _ (atMostOneSymbol_cofree P.obj P.property))
      (cofree _ (atMostOneSymbol_cofree _ (atMostOneSymbol_cofree P.obj P.property)))).symm
  left_counit P := ObjectProperty.hom_ext _
    ((cofree P.obj P.property).dig_der (cofree _ (atMostOneSymbol_cofree P.obj P.property)))
  right_counit P := ObjectProperty.hom_ext _
    ((cofree P.obj P.property).dig_map_der
      (cofree _ (atMostOneSymbol_cofree P.obj P.property)))

end KarCfg

end Contraction.AtOne
