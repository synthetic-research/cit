import TranscendentalSyntaxMathlib.Algebra.LafontCategories
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.CodeEncoders
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.MergingCopies

/-!
# Every object of Kar(Cfg) is a retract of `({b}, χ_1)`

Paper III (Logic) at main 3bba7dd3, the second sentences of Theorem 8.7 (LOG-132) (2) and (3),
Corollary 8.8 (LOG-451) and Lemma 8.34 (LOG-470) on every object of `Kar(Cfg)`, for `Sym`
infinite, by Steps 7 (c) and 8 of the proof of Theorem 8.7, with `{b}` the interface with the
sign `+` and the codes of `Lists/AtOne/Cfg/CodeEncoders.lean`. In diagrammatic order, `f ≫ g` is
the paper's `g ∘ f`.

* **The codes are morphisms of `Kar(Cfg)`** (Step 7 (c)): for every interface `R` without `b`,
  each configuration of `enc(R)` and of `adec(R)` has exactly one literal on `b`
  (`CfgCodes.literalCount_encClause`, `CfgCodes.literalCount_adecClause`), so
  `χ_1 ∘ enc(R) = enc(R)` and `adec(R) ∘ χ_1 = adec(R)` (`CfgCodes.enc_comp_chiOne`,
  `CfgCodes.chiOne_comp_adec`), and `enc(R) : R → ({b}, χ_1)` and `adec(R) : ({b}, χ_1) → R`
  are morphisms of `Kar(Cfg)` (`KarCfg.encHom`, `KarCfg.adecHom`).
* **The second sentence of (2)**: every object `(R, φ)` is a retract of `({b}, χ_1)` for every
  symbol `b` not in `R`, through `enc(R) ∘ φ` and `φ ∘ adec(R)`, as `adec(R) ∘ enc(R) = id_R`
  (`KarCfg.retractOfNotMem`, `CfgCodes.enc_comp_adec`); and so for every symbol `b`, `b` in `R`
  included, through the code symbol of `(R, φ)` and the renaming isomorphism
  `({b'}, χ_1) ≅ ({b}, χ_1)` (`KarCfg.retractCodeObj`, `KarCfg.codeSymbol`, `KarCfg.codeIso`).
* **The second sentence of (3)**: a cofree commutative comonoid on every object, split out of the
  one on `({b}, χ_1)` of (1) (`KarCfg.cofreeOneLiteral`) by Step 8, with the canonical splitting
  in `Kar(Cfg)` (`CofreeCommComon.ofRetractKaroubi`), for the code symbol `b`
  (`KarCfg.cofreeOf`). As `Kar(Cfg)` is symmetric monoidal closed (`KarCfg.symmetricCategory`,
  `KarCfg.monoidalClosed`), it is a Lafont category (`KarCfg.isLafont`, an instance of
  `Contraction.IsLafont`).
* **Corollary 8.8 on `Kar(Cfg)`**: with these comonoids, those of Theorem 8.7(3), in place of
  those of 8.7(5), `(!, d, dig)` is a comonad on all of `Kar(Cfg)` (`KarCfg.freeExpComonad`,
  by `CofreeCommComon.comonad`).
* **Lemma 8.34 on every object**: every cofree commutative comonoid on every object has a family
  that merges copies (`KarCfg.exists_isMerging_every`), by `KarCfg.exists_isMerging_of_retract`.

The declarations over at most one symbol in `Lists/AtOne/Cfg/CofreeComonoids.lean` and
`Lists/AtOne/Cfg/MergingCopies.lean` stay, as `Lists/AtOne/Cfg/MergingTrees.lean` uses them.

Not here: Step 7 (b), `enc(R) ∘ adec(R) = symm(R)`, for any interface, which the retracts do not
need (`Lists/AtOne/Cfg/Encoders.lean` proves it for the empty interface and for the interfaces
with one symbol other than `b`, for its own codes, which are not identified with `CfgCodes.enc`
and `CfgCodes.adec`); the first sentence of (2) for the interfaces that contain `b`, which the
code symbol avoids; the comonoids of (4) and (5); and, in Corollary 8.8, `m` and
`u^♯ = e^{enc(R) ∘ u}`.

Package declarations used: `CofreeCommComon` (from `Algebra/CofreeComonoids.lean`);
`CofreeCommComon.comonad` (from `Algebra/FreeExponential.lean`); `CofreeCommComon.ofRetractKaroubi`
(from `Algebra/KaroubiCofree.lean`); `IsLafont` (from `Algebra/LafontCategories.lean`);
`CfgCodes.Place`, `CfgCodes.adec`, `CfgCodes.adecClause`, `CfgCodes.disjoint_positive`,
`CfgCodes.enc`, `CfgCodes.encClause`, `CfgCodes.enc_comp_adec`, `CfgCodes.toSym_adec`,
`CfgCodes.toSym_enc` (from `Lists/AtOne/Cfg/CodeEncoders.lean`); `CfgCodes.eq_of_single_ne_zero`,
`CfgCodes.eq_of_smul_single_ne_zero` (from `Lists/AtOne/Cfg/Codes.lean`);
`InterfaceCfg.chiOne_comp_eq_self_of`, `KarCfg.codeIso`, `KarCfg.codeObj`, `KarCfg.codeSymbol`,
`KarCfg.codeSymbol_notMem`, `KarCfg.decompRetract` (from `Lists/AtOne/Cfg/CofreeComonoids.lean`);
`KarCfg.cofreeOneLiteral`, `KarCfg.ofInterface` (from `Lists/AtOne/Cfg/CofreeOneLiteral.lean`);
`InterfaceCfg`, `InterfaceCfg.of` (from `Lists/AtOne/Cfg/Interfaces.lean`); `KarCfg` (from
`Lists/AtOne/Cfg/Karoubi.lean`); `KarCfg.IsMerging`, `KarCfg.exists_isMerging_of_retract` (from
`Lists/AtOne/Cfg/MergingCopies.lean`); `InterfaceCfg.chiOne` (from
`Lists/AtOne/Cfg/OneLiteral.lean`); `InterfaceCfg.comp_chiOne_eq_self_iff` (from
`Lists/AtOne/Cfg/OneOutputExponentials.lean`); `Interface.sum_single_symbols` (from
`Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`, `CfgSeries.exists_of_tsum_ne_zero` (from
`Lists/AtOne/Cfg/Product.lean`); `Configuration.ofFamily_sum_elim_eq` (from
`Lists/AtOne/Cfg/Wires.lean`); `Interface`, `Interface.place`, the field `Interface.symbols` (from
`Lists/AtOne/Prog/Interfaces.lean`); `Configuration.literalCount`,
`Configuration.literalCount_ofMultiset` (from `Lists/AtOne/Series.lean`); `Configuration`,
`Configuration.ofFamily` (from `Lists/ConfigurationAlgebra/Configuration.lean`).

Core declarations used: `Sign`, `Sign.pos`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Idempotents

universe u

namespace CfgCodes

variable {Sym : Type u} (nil : Sym) {ι : Type*} [Fintype ι]

/-- **Each clause of the encoder has exactly one literal on `b`**, its literal `b⁺(c_n(y))`, for
`b` not among the symbols `sym a`. -/
theorem literalCount_encClause [DecidableEq Sym] {b : Sym} {sym : ι → Sym} (sg : ι → Sign)
    (hb : ∀ a, sym a ≠ b) {n : ι → ℕ} (v : Place n → ℕ) :
    (Configuration.ofFamily (encClause nil b sym sg v)).literalCount b = 1 := by
  rw [encClause, Configuration.ofFamily_sum_elim_eq, Configuration.literalCount_ofMultiset,
    Multiset.countP_add, Multiset.countP_eq_zero.2, zero_add]
  · refine (Multiset.countP_eq_card.2 fun x hx => ?_).trans ?_
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      simp
    · simp
  · intro x hx
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx
    simp [hb]

/-- **Each clause of the averaged decoder has exactly one literal on `b`**, its literal
`b⁻(c_n(y))`, for `b` not among the symbols `sym a`. -/
theorem literalCount_adecClause [DecidableEq Sym] {b : Sym} {sym : ι → Sym} (sg : ι → Sign)
    (hb : ∀ a, sym a ≠ b) {n : ι → ℕ} (v : Place n → ℕ) :
    (Configuration.ofFamily (adecClause nil b sym sg v)).literalCount b = 1 := by
  rw [adecClause, Configuration.ofFamily_sum_elim_eq, Configuration.literalCount_ofMultiset,
    Multiset.countP_add, Multiset.countP_eq_zero.2, zero_add]
  · refine (Multiset.countP_eq_card.2 fun x hx => ?_).trans ?_
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      simp
    · simp
  · intro x hx
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx
    simp [hb]

/-- **`χ_1 ∘ enc(R) = enc(R)` for every interface `R` without `b`** (Paper III at main 3bba7dd3,
the proof of Theorem 8.7, Step 7 (c)): each configuration of `enc(R)` has exactly one literal
on `b`. -/
theorem enc_comp_chiOne [Infinite Sym] (b : Sym) (R : Interface Sym) (hb : b ∉ R.symbols) :
    enc nil b R hb ≫ InterfaceCfg.chiOne _ = enc nil b R hb := by
  classical
  have hne : ∀ a : R.symbols, (a : Sym) ≠ b := fun a h => hb (h ▸ a.2)
  refine (InterfaceCfg.comp_chiOne_eq_self_iff
    (Interface.place _ _ (disjoint_positive hb)) _).2 fun K hK => ?_
  rw [toSym_enc] at hK
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hK
  rw [eq_of_single_ne_zero hn]
  exact (Interface.sum_single_symbols b .pos _).trans
    (literalCount_encClause nil _ hne _)

/-- **`adec(R) ∘ χ_1 = adec(R)` for every interface `R` without `b`** (Step 7 (c)): each
configuration of `adec(R)` has exactly one literal on `b`. -/
theorem chiOne_comp_adec [Infinite Sym] (b : Sym) (R : Interface Sym) (hb : b ∉ R.symbols) :
    InterfaceCfg.chiOne _ ≫ adec nil b R hb = adec nil b R hb := by
  classical
  have hne : ∀ a : R.symbols, (a : Sym) ≠ b := fun a h => hb (h ▸ a.2)
  refine InterfaceCfg.chiOne_comp_eq_self_of
    (Interface.place _ _ (disjoint_positive hb).symm) _ fun K hK => ?_
  rw [toSym_adec] at hK
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hK
  rw [eq_of_smul_single_ne_zero hn]
  exact (Interface.sum_single_symbols b .pos _).trans
    (literalCount_adecClause nil _ hne _)

end CfgCodes

namespace KarCfg

variable {Sym : Type u} [Infinite Sym]

/-- **`enc(R) : (R, id_R) → ({b}, χ_1)`** for every interface `R` without `b`, a morphism of
`Kar(Cfg)` (Step 7 (c)). -/
noncomputable def encHom (nil b : Sym) (R : Interface Sym) (hb : b ∉ R.symbols) :
    ofInterface (InterfaceCfg.of R) ⟶ codeObj b :=
  ⟨CfgCodes.enc nil b R hb, (Category.id_comp _).trans (CfgCodes.enc_comp_chiOne nil b R hb)⟩

/-- **`adec(R) : ({b}, χ_1) → (R, id_R)`** for every interface `R` without `b`, a morphism of
`Kar(Cfg)` (Step 7 (c)). -/
noncomputable def adecHom (nil b : Sym) (R : Interface Sym) (hb : b ∉ R.symbols) :
    codeObj b ⟶ ofInterface (InterfaceCfg.of R) :=
  ⟨CfgCodes.adec nil b R hb,
    ((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans
      (CfgCodes.chiOne_comp_adec nil b R hb)⟩

/-- **Theorem 8.7 (2), second sentence, for every object and every symbol `b` not in its
interface** (Step 7 (c)): `(R, φ)` is a retract of `({b}, χ_1)` through `enc(R) ∘ φ` and
`φ ∘ adec(R)`, as `adec(R) ∘ enc(R) = id_R` (`CfgCodes.enc_comp_adec`), with `lst() := nil`. -/
noncomputable def retractOfNotMem (nil b : Sym) (P : KarCfg Sym) (hb : b ∉ P.X.symbols) :
    Retract P (codeObj b) :=
  (decompRetract P).trans
    ⟨encHom nil b P.X hb, adecHom nil b P.X hb,
      Karoubi.hom_ext _ _ (CfgCodes.enc_comp_adec nil b P.X hb)⟩

/-- **Theorem 8.7 (2), second sentence, for every object and every symbol `b`** (Step 7 (c)):
`(R, φ)` is a retract of `({b'}, χ_1)` for its code symbol `b'` (`KarCfg.retractOfNotMem`), so
of `({b}, χ_1)` through the renaming isomorphism (`KarCfg.codeIso`); `b` may be in `R`. -/
noncomputable def retractCodeObj (nil b : Sym) (P : KarCfg Sym) : Retract P (codeObj b) :=
  (retractOfNotMem nil (codeSymbol P) P (codeSymbol_notMem P)).trans
    (Retract.ofIso (codeIso (codeSymbol P) b))

/-- **Theorem 8.7 (3), second sentence: a cofree commutative comonoid on every object**
`(R, φ)`, split out of the one on `({b}, χ_1)` (`KarCfg.cofreeOneLiteral`, Theorem 8.7 (1)) as
in Step 8, by the canonical splitting of `q := (enc(R) ∘ φ ∘ adec(R) ∘ χ_1)^♯`
(`CofreeCommComon.ofRetractKaroubi`), with `b` the code symbol of `(R, φ)` and `lst() := b`. -/
noncomputable def cofreeOf (P : KarCfg Sym) : CofreeCommComon P :=
  (cofreeOneLiteral _).ofRetractKaroubi
    (retractOfNotMem (codeSymbol P) (codeSymbol P) P (codeSymbol_notMem P))

/-- **`Kar(Cfg)` is a Lafont category** (Theorem 8.7 (3), second sentence): it is symmetric
monoidal closed (`KarCfg.symmetricCategory`, `KarCfg.monoidalClosed`), and every object has a
cofree commutative comonoid (`KarCfg.cofreeOf`). -/
instance isLafont : IsLafont (KarCfg Sym) :=
  ⟨fun P => ⟨cofreeOf P⟩⟩

/-- **Corollary 8.8 on `Kar(Cfg)`: the free exponential is a comonad**, `(!, d, dig)` with
`!f := (f ∘ d)^♯` and `dig := id^♯` for the cofree commutative comonoids of `KarCfg.cofreeOf`
(`CofreeCommComon.comonad`). -/
noncomputable def freeExpComonad : Comonad (KarCfg Sym) :=
  CofreeCommComon.comonad cofreeOf

/-- **Lemma 8.34 on every object**: every cofree commutative comonoid on an object of `Kar(Cfg)`,
a retract of `({b}, χ_1)` for its code symbol `b` (`KarCfg.retractOfNotMem`), has a family that
merges copies; among them `KarCfg.cofreeOf`. -/
theorem exists_isMerging_every (P : KarCfg Sym) (D : CofreeCommComon P) : ∃ J, IsMerging D J :=
  exists_isMerging_of_retract
    (retractOfNotMem (codeSymbol P) (codeSymbol P) P (codeSymbol_notMem P)) D

end KarCfg

end Contraction.AtOne
