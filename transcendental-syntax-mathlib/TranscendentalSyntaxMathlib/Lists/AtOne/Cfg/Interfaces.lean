import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Injectivity
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Interfaces

/-!
# Paper III's Cfg on its own interfaces

Paper III (Logic) at main 556a49f3, Definition 8.1 (LOG-125) and Theorem 8.3 (LOG-127), for the
paper's own interfaces, finite sets of symbols of the one set `Sym` with a sign each, and for its
series over `Sym`. `CalculusCfg` (`Lists/AtOne/Cfg/Category.lean`) is `Cfg` on finite types of
signed ports; this module builds `Cfg` on the interfaces of Paper III's `Prog`
(`InterfaceProg`, `Lists/AtOne/Prog/Interfaces.lean`), as that module builds `Prog` from Prog of
the calculus.

* **Series in `Sym`** (`SortedCfgSeries.unsort`): a sorted series under the product over
  `Sym ⊕ Sym`, read in `Sym` with the weights that `sortSeries.symm` gives it. The reading sends
  the product to the product (`SortedCfgSeries.unsort_add`), `[ ]` to `[ ]`
  (`SortedCfgSeries.unsort_zero`), the expectation on the heads of `R` to the expectation on `R`
  (`SortedCfgSeries.unsort_execute`) and exponentials to exponentials
  (`SortedCfgSeries.unsort_exp`).
* **The category** (`InterfaceCfg`): the interfaces, with the morphisms of Paper III's `Prog`,
  `Cfg(R, S) := Prog(R, S)` (`InterfaceCfg.homEquivProg`, which keeps the series read in `Sym`).
  Read in `Sym`, for interfaces with pairwise no common symbol, its morphisms `R → S` are the
  series that lie on `R* ⊗ S` (`InterfaceCfg.homEquiv`), the composite is
  `Z' ∘ Z := E_S[Z · Z']` (`InterfaceCfg.toSym_comp`), and the identity is `e^{w_R}`
  (`InterfaceCfg.toSym_id`): Definition 8.1.
* **Theorem 8.3 (1).** It is symmetric monoidal and compact closed, with the tensor product of
  interfaces, the unit `I := ∅` and the duals `R*` (`InterfaceCfg.symmetricCategory`,
  `InterfaceCfg.rigidCategory`), its structure carried over from `CalculusCfg` along wires, as for
  `InterfaceProg`; for `Sym` infinite it is equivalent to `CalculusCfg` by a monoidal functor
  (`InterfaceCfg.equivalence`). Read in `Sym`, `Z ⊗ Z' = Z · Z'`, along any placement of the
  symbols (`InterfaceCfg.toSym_tensorHom`) and for interfaces with pairwise no common symbol
  along theirs (`InterfaceCfg.toSym_tensorHom_of_disjoint`), and cup and cap are `e^{w_R}`
  (`InterfaceCfg.toSym_cup`, `InterfaceCfg.toSym_cap`). Its structure maps are the exponentials
  of those of Paper III's `Prog` (`InterfaceCfg.exponential_structure`).
* **Theorem 8.3 (2).** The hom-sets are closed under all sums, also infinite ones
  (`InterfaceCfg.sum`), and multiples by numbers in `[0, ∞]` (`InterfaceCfg.smul`), read in `Sym`
  as sums and multiples of series (`InterfaceCfg.toSym_sum`, `InterfaceCfg.toSym_smul`), and
  composition and the tensor product keep them in each argument; the zero series is a zero
  morphism. The scalars are the series without literals (`InterfaceCfg.scalarEquiv`), those of
  `Prog` (`InterfaceCfg.scalarEquiv_homEquivProg`); they compose by the product
  (`InterfaceCfg.scalarEquiv_comp`), and `id_I = [ ]` (`InterfaceCfg.scalarEquiv_id`).
* **Theorem 8.3 (3), but the composition law.** The exponential of a morphism `f` of Paper III's
  `Prog` (`InterfaceCfg.exponential`), the identity on objects, is `e^f` read in `Sym`
  (`InterfaceCfg.toSym_exponential`). It keeps identities and tensor products
  (`InterfaceCfg.exponential_id`, `InterfaceCfg.exponential_tensorHom`). The composition law
  rests on Lemma 8.2 and is proved in `Lists/AtOne/Graded/InterfaceExponential.lean`, with the
  theorem in one statement.
* **Theorem 8.3 (4).** The exponential is injective on the morphisms with finite weights and on
  those with one output, both read in `Sym`
  (`InterfaceCfg.exponential_injective_of_ne_top`,
  `InterfaceCfg.exponential_injective_of_oneOutput`), and it is not faithful: for the points
  `f := ∞ [a⁺]` and `f' := f + [a⁺, a⁺]` of the interface `{a}` with the sign `+`, where
  `a⁺ := a⁺(nil)`, `e^f = e^{f'}` and `f ≠ f'` (`InterfaceCfg.exponential_witness`).

Package declarations used: `Contraction.Logic.Prog`, `Contraction.Logic.Prog.wires`,
`Contraction.Logic.Prog.wiresIso`, `Contraction.Logic.Prog.tensorHom_wires`,
`Contraction.Logic.Prog.wires_comp_series`, `Contraction.Logic.Prog.comp_wires_series`,
`Contraction.Logic.Prog.coevaluation_ofDual_series`,
`Contraction.Logic.Prog.evaluation_ofDual_series`, `Contraction.Logic.sumElimEmbedding`;
`sortSeries`, `CalculusProg.toSym`, `CalculusProg.toSym_wires`, `CalculusProg.wireSeries`,
`CalculusProg.toCfg`, `CalculusProg.relabellingToCfg`, `CalculusProg.pairingToCfg`;
`Interface`, `Interface.place`, `Interface.copy`, `Interface.tensor`,
`Interface.tensorRelabelling`, `Interface.emptyRelabelling`, `Interface.ofEmbedding`,
`InterfaceProg`, `InterfaceProg.toSym`, `InterfaceProg.homEquiv`, `InterfaceProg.toSym_id`,
`InterfaceProg.liesOn_empty_iff_isScalar`; `CalculusCfg`, `CalculusCfg.homEquiv`,
`CalculusCfg.exponential`, `CalculusCfg.exponential_wires`, `CalculusCfg.exponential_id`,
`CalculusCfg.exponential_tensorHom`, `CalculusCfg.exponential_coevaluation`,
`CalculusCfg.exponential_evaluation`, `CalculusCfg.sum`, `CalculusCfg.smul`,
`SortedCfgSeries.exp_relabel`; `CfgSeries.pushforward_mul`, `CfgSeries.pushforward_exp`,
`CfgSeries.pushforward_expect`, `CfgSeries.exp_injective_of_ne_top`,
`CfgSeries.exp_injective_of_literalsOn`, `CfgSeries.exp_single_top_mul_exp_single`.
-/

namespace Contraction

open TranscendentalSyntax AtOne

universe u

section Sorting

variable {Sym : Type u}

/-- Sorting keeps the product of configurations. -/
theorem Configuration.sort_mul (E E' : Configuration Sym) : (E * E').sort = E.sort * E'.sort :=
  Configuration.mapSymbols_mul _ _ E E'

end Sorting

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Contraction.Logic
open Function (Embedding)
open scoped ENNReal

universe u

/-! ## Paper III's series under the product are sorted series -/

namespace SortedCfgSeries

variable {Sym : Type u}

/-- **A sorted series under the product, read in `Sym`**: each configuration over `Sym` has the
weight of its sorted form (`Configuration.sort`), the symbols of literals to the left and those
inside terms to the right. These are the weights that `sortSeries.symm` gives in `Prog`. -/
noncomputable def unsort (τ : SortedCfgSeries Sym Sym) : CfgSeries Sym :=
  CfgSeries.ofSeries (sortSeries.symm τ.toSorted)

theorem unsort_apply (τ : SortedCfgSeries Sym Sym) (E : Configuration Sym) :
    unsort τ E = τ.val E.sort :=
  rfl

theorem unsort_injective :
    Function.Injective (unsort : SortedCfgSeries Sym Sym → CfgSeries Sym) :=
  fun _ _ h => toSorted_injective (sortSeries.symm.injective h)

/-- The image of a series over `Sym` under sorting has, at a sorted configuration, the weight of
the configuration. -/
theorem pushforward_sort_apply (X : CfgSeries Sym) (E : Configuration Sym) :
    CfgSeries.pushforward Configuration.sort X E.sort = X E :=
  Series.pushforward_apply_of_injective Configuration.sort_injective X E

/-- A sorted series is the image under sorting of its reading in `Sym`. -/
theorem val_eq_pushforward_unsort (τ : SortedCfgSeries Sym Sym) :
    τ.val = CfgSeries.pushforward Configuration.sort (unsort τ) :=
  (congrArg Subtype.val (sortSeries.apply_symm_apply τ.toSorted)).symm

theorem unsort_eq_of_val_eq {τ : SortedCfgSeries Sym Sym} {X : CfgSeries Sym}
    (h : τ.val = CfgSeries.pushforward Configuration.sort X) : unsort τ = X :=
  CfgSeries.ext fun E => by rw [unsort_apply, h, pushforward_sort_apply]

/-- **Reading in `Sym` keeps the product**, the sum of the rules of execution in `Cfg`. -/
theorem unsort_add (σ τ : SortedCfgSeries Sym Sym) : unsort (σ + τ) = unsort σ * unsort τ :=
  unsort_eq_of_val_eq (by
    rw [val_add, val_eq_pushforward_unsort σ, val_eq_pushforward_unsort τ,
      CfgSeries.pushforward_mul Configuration.sort_mul])

/-- Reading in `Sym` keeps `[ ]`, the zero of the rules of execution in `Cfg`. -/
theorem unsort_zero : unsort (0 : SortedCfgSeries Sym Sym) = 1 :=
  unsort_eq_of_val_eq (by rw [val_zero, CfgSeries.pushforward_one Configuration.sort_one])

/-- **Reading in `Sym` keeps the expectation**: the expectation on the heads in `R`, read in
`Sym`, is the expectation on `R`. -/
theorem unsort_execute (R : Set Sym) (τ : SortedCfgSeries Sym Sym) :
    unsort (ExecutionRules.execute R τ) = CfgSeries.expect R (unsort τ) :=
  unsort_eq_of_val_eq (by
    show CfgSeries.expect (Sum.inl '' R) τ.val = _
    rw [val_eq_pushforward_unsort τ]
    exact (CfgSeries.pushforward_expect Sum.inl_injective Sum.inr_injective R (unsort τ)).symm)

/-- **Reading in `Sym` keeps exponentials.** -/
theorem unsort_exp (σ : SortedSeries Sym Sym) :
    unsort (exp σ) = CfgSeries.exp (CfgSeries.ofSeries (sortSeries.symm σ)) :=
  unsort_eq_of_val_eq (by
    rw [exp_val, CfgSeries.pushforward_exp Configuration.sort_mul Configuration.sort_one]
    congr 1
    exact (congrArg Subtype.val (sortSeries.apply_symm_apply σ)).symm)

end SortedCfgSeries

/-! ## Morphisms of Cfg of the calculus read in `Sym` -/

namespace CalculusCfg

section Wires

variable {Γ : Type u} {R S Q : CalculusProg Γ}

/-- **The exponential commutes with wires first**: `e^{w ≫ f} = w ≫ e^f` for the wires `w` of a
relabelling, with no use of Lemma 8.2, as composing with wires relabels. -/
theorem exponential_wires_comp (e : Prog.Relabelling R S) (f : S ⟶ Q) :
    exponential (Prog.wires e ≫ f) =
      Prog.wires (CalculusProg.relabellingToCfg e) ≫ exponential f := by
  apply Prog.hom_ext
  rw [exponential_series, Prog.wires_comp_series, SortedCfgSeries.exp_relabel,
    Prog.wires_comp_series, exponential_series]
  rfl

/-- **The exponential commutes with wires last**: `e^{f ≫ w} = e^f ≫ w`. -/
theorem exponential_comp_wires (f : R ⟶ S) (e : Prog.Relabelling S Q) :
    exponential (f ≫ Prog.wires e) =
      exponential f ≫ Prog.wires (CalculusProg.relabellingToCfg e) := by
  apply Prog.hom_ext
  rw [exponential_series, Prog.comp_wires_series, SortedCfgSeries.exp_relabel,
    Prog.comp_wires_series, exponential_series]
  rfl

end Wires

variable {Sym : Type u}

/-- A morphism of `Cfg` of the calculus, read in `Sym` along a placement of its ports: a series
under the product over `Sym`. -/
noncomputable def toSym {R S : CalculusCfg Sym} (i : R.ports ⊕ S.ports ↪ Sym) (f : R ⟶ S) :
    CfgSeries Sym :=
  SortedCfgSeries.unsort (ExecutionRules.relabel i f.series)

theorem toSym_injective {R S : CalculusCfg Sym} (i : R.ports ⊕ S.ports ↪ Sym) :
    Function.Injective (toSym i : (R ⟶ S) → CfgSeries Sym) := fun _ _ h =>
  Prog.hom_ext (ExecutionRules.relabel_injective i (SortedCfgSeries.unsort_injective h))

/-- Read in `Sym`, a morphism of `Cfg` between interfaces of `Prog` is the series of the morphism
of `Prog` that it is (`homEquiv`). -/
theorem toSym_eq {R S : CalculusProg Sym} (i : R.ports ⊕ S.ports ↪ Sym)
    (f : R.toCfg ⟶ S.toCfg) :
    toSym i f = CfgSeries.ofSeries (CalculusProg.toSym i (homEquiv R S f)) :=
  rfl

/-- **The exponential, read in `Sym`**: `e^f` is the exponential of the series of `f`. -/
theorem toSym_exponential {R S : CalculusProg Sym} (i : R.ports ⊕ S.ports ↪ Sym) (f : R ⟶ S) :
    toSym (R := R.toCfg) (S := S.toCfg) i (exponential f) =
      CfgSeries.exp (CfgSeries.ofSeries (CalculusProg.toSym i f)) :=
  (congrArg SortedCfgSeries.unsort (SortedCfgSeries.exp_relabel i f.series).symm).trans
    (SortedCfgSeries.unsort_exp _)

/-- **The composite is `E_S[Z · Z']`, computed in `Sym`** (Definition 8.1): for interfaces placed
in `Sym` with pairwise disjoint images, the composite read in `Sym` is the expectation on the
symbols of `S` of the product of the two morphisms read in `Sym`. -/
theorem toSym_comp {R S Q : CalculusCfg Sym} (iR : R.ports ↪ Sym) (iS : S.ports ↪ Sym)
    (iQ : Q.ports ↪ Sym) (hRS : ∀ a b, iR a ≠ iS b) (hRQ : ∀ a b, iR a ≠ iQ b)
    (hSQ : ∀ a b, iS a ≠ iQ b) (f : R ⟶ S) (g : S ⟶ Q) :
    toSym (sumElimEmbedding iR iQ hRQ) (f ≫ g) =
      CfgSeries.expect (Set.range iS)
        (toSym (sumElimEmbedding iR iS hRS) f * toSym (sumElimEmbedding iS iQ hSQ) g) := by
  let κ : (R.ports ⊕ Q.ports) ⊕ S.ports ↪ Sym :=
    sumElimEmbedding (sumElimEmbedding iR iQ hRQ) iS (by
      rintro (a | c) b
      exacts [hRS a b, fun h => hSQ b c h.symm])
  have h1 : ExecutionRules.relabel (sumElimEmbedding iR iQ hRQ) (f ≫ g).series =
      ExecutionRules.relabel κ (Prog.compSeries f g) := by
    rw [Prog.comp_def, ← Prog.relabel_inl_comp, ExecutionRules.relabel_relabel]
    exact ExecutionRules.relabel_congr (fun _ => rfl) _
  have hS : κ '' Set.range Sum.inr = Set.range iS := by
    rw [← Set.range_comp]
    rfl
  have hl : ∀ x, (Prog.leftIn R S Q).trans κ x = sumElimEmbedding iR iS hRS x := by
    rintro (a | b) <;> rfl
  have hr : ∀ x, (Prog.rightIn R S Q).trans κ x = sumElimEmbedding iS iQ hSQ x := by
    rintro (b | c) <;> rfl
  unfold toSym
  rw [h1]
  show SortedCfgSeries.unsort (ExecutionRules.relabel κ (ExecutionRules.execute (Set.range Sum.inr)
    (ExecutionRules.relabel (Prog.leftIn R S Q) f.series +
      ExecutionRules.relabel (Prog.rightIn R S Q) g.series))) = _
  rw [ExecutionRules.relabel_execute, map_add, ExecutionRules.relabel_relabel,
    ExecutionRules.relabel_relabel, hS, ExecutionRules.relabel_congr hl,
    ExecutionRules.relabel_congr hr, SortedCfgSeries.unsort_execute, SortedCfgSeries.unsort_add]

/-- **The tensor of morphisms is their product** (Definition 8.1, `Z ⊗ Z' := Z · Z'`), read in
`Sym` along a placement of `R ⊗ R'` and `S ⊗ S'`. -/
theorem toSym_tensorHom {R S R' S' : CalculusCfg Sym}
    (i : (R.ports ⊕ R'.ports) ⊕ (S.ports ⊕ S'.ports) ↪ Sym) (f : R ⟶ S) (g : R' ⟶ S') :
    toSym (R := R ⊗ R') (S := S ⊗ S') i (f ⊗ₘ g) =
      toSym ((Embedding.sumMap Embedding.inl Embedding.inl).trans i) f *
        toSym ((Embedding.sumMap Embedding.inr Embedding.inr).trans i) g := by
  unfold toSym
  rw [Prog.tensorHom_def', Prog.tensorHom_series, map_add, ← ExecutionRules.relabel_trans,
    ← ExecutionRules.relabel_trans, SortedCfgSeries.unsort_add]

/-- Composing with wires first moves the placement of the domain along them. -/
theorem toSym_wires_comp {R S Q : CalculusCfg Sym} (i : R.ports ⊕ Q.ports ↪ Sym)
    (e : Prog.Relabelling R S) (f : S ⟶ Q) :
    toSym i (Prog.wires e ≫ f) =
      toSym ((Embedding.sumMap e.toEquiv.symm.toEmbedding (Embedding.refl _)).trans i) f := by
  unfold toSym
  rw [Prog.wires_comp_series, ← ExecutionRules.relabel_trans]

/-- Composing with wires last moves the placement of the codomain along them. -/
theorem toSym_comp_wires {Q R S : CalculusCfg Sym} (i : Q.ports ⊕ S.ports ↪ Sym)
    (f : Q ⟶ R) (e : Prog.Relabelling R S) :
    toSym i (f ≫ Prog.wires e) =
      toSym ((Embedding.sumMap (Embedding.refl _) e.toEquiv.toEmbedding).trans i) f := by
  unfold toSym
  rw [Prog.comp_wires_series, ← ExecutionRules.relabel_trans]

/-- A morphism read along two placements that agree. -/
theorem toSym_congr {R S : CalculusCfg Sym} {i j : R.ports ⊕ S.ports ↪ Sym}
    (h : ∀ x, i x = j x) (f : R ⟶ S) : toSym i f = toSym j f := by
  rw [show i = j from DFunLike.ext _ _ h]

/-- The unit `I → R* ⊗ R` of Cfg of the calculus, read in `Sym`, is the identity of `R`. -/
theorem toSym_coevaluation_ofDual (R : CalculusCfg Sym)
    (j : (Prog.unit : CalculusCfg Sym).ports ⊕ (Prog.tensorObj (Prog.dual R) R).ports ↪ Sym) :
    toSym j (Prog.coevaluation (Prog.Pairing.ofDual R)) =
      toSym (R := R) (S := R) (Embedding.inr.trans j) (𝟙 R) := by
  unfold toSym
  rw [Prog.coevaluation_ofDual_series]
  exact congrArg SortedCfgSeries.unsort (ExecutionRules.relabel_trans _ j _).symm

/-- The counit `R ⊗ R* → I` of Cfg of the calculus, read in `Sym`, is the identity of `R`. -/
theorem toSym_evaluation_ofDual (R : CalculusCfg Sym)
    (j : (Prog.tensorObj R (Prog.dual R)).ports ⊕ (Prog.unit : CalculusCfg Sym).ports ↪ Sym) :
    toSym j (Prog.evaluation (Prog.Pairing.ofDual R)) =
      toSym (R := R) (S := R) (Embedding.inl.trans j) (𝟙 R) := by
  unfold toSym
  rw [Prog.evaluation_ofDual_series]
  exact congrArg SortedCfgSeries.unsort (ExecutionRules.relabel_trans _ j _).symm

/-- A sum of morphisms of Cfg of the calculus, read in `Sym`, is the sum of their readings. -/
theorem toSym_sum {R S : CalculusCfg Sym} {ι : Type*} (i : R.ports ⊕ S.ports ↪ Sym)
    (f : ι → (R ⟶ S)) : toSym i (sum f) = ∑' j, toSym i (f j) :=
  CfgSeries.ext fun E =>
    (congrArg (fun σ : CfgSeries (Sym ⊕ Sym) => σ E.sort) (relabel_sum_val i f)).trans
      ((CfgSeries.tsum_apply _ _).trans (CfgSeries.tsum_apply (fun j => toSym i (f j)) E).symm)

/-- A multiple of a morphism of Cfg of the calculus, read in `Sym`, is the multiple of its
reading. -/
theorem toSym_smul {R S : CalculusCfg Sym} (i : R.ports ⊕ S.ports ↪ Sym) (c : ℝ≥0∞)
    (f : R ⟶ S) : toSym i (smul c f) = c • toSym i f :=
  CfgSeries.ext fun E =>
    congrArg (fun σ : CfgSeries (Sym ⊕ Sym) => σ E.sort) (relabel_smul_val i c f)

/-- The zero morphism of Cfg of the calculus, read in `Sym`, is the zero series. -/
theorem toSym_zero {R S : CalculusCfg Sym} (i : R.ports ⊕ S.ports ↪ Sym) :
    toSym i (zero R S) = 0 :=
  CfgSeries.ext fun E => congrArg (fun σ : CfgSeries (Sym ⊕ Sym) => σ E.sort)
    ((relabel_sum_val i (PEmpty.elim : PEmpty.{1} → (R ⟶ S))).trans tsum_empty)

end CalculusCfg

/-! ## The category -/

namespace Interface

variable {Sym : Type u}

/-- An interface as an object of Cfg of the calculus: its symbols are its ports. -/
abbrev toCfg (R : Interface Sym) : CalculusCfg Sym :=
  R.toProg.toCfg

theorem toCfg_dual (R : Interface Sym) : R.dual.toCfg = Prog.dual R.toCfg :=
  rfl

end Interface

/-- **Paper III's `Cfg`** (Paper III at main 556a49f3, Definition 8.1, LOG-125): its objects are
the interfaces, finite sets of symbols of `Sym` with a sign each, and its morphisms `R → S` those
of Cfg of the calculus between their finite types of symbols, which are those of Paper III's
`Prog` (`homEquivProg`). Read in `Sym`, they are the series that lie on `R* ⊗ S` (`homEquiv`),
the composite is `E_S[Z · Z']` (`toSym_comp`) and the identity is `e^{w_R}` (`toSym_id`). -/
abbrev InterfaceCfg (Sym : Type u) : Type u :=
  InducedCategory (CalculusCfg Sym) (Interface.toCfg (Sym := Sym))

namespace InterfaceCfg

variable {Sym : Type u}

/-- The functor to Cfg of the calculus: an interface goes to its finite type of symbols, a
morphism to itself. It is full and faithful. -/
noncomputable abbrev toCalculus : InterfaceCfg Sym ⥤ CalculusCfg Sym :=
  inducedFunctor _

/-- A morphism `R → S` read in `Sym`, along a placement of the symbols of `R` and of `S`. -/
noncomputable def toSym {R S : InterfaceCfg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : R ⟶ S) : CfgSeries Sym :=
  CalculusCfg.toSym (R := Interface.toCfg R) (S := Interface.toCfg S) i f.hom

theorem toSym_injective {R S : InterfaceCfg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym) :
    Function.Injective (toSym i : (R ⟶ S) → CfgSeries Sym) := fun _ _ h =>
  InducedCategory.hom_ext
    (CalculusCfg.toSym_injective (R := Interface.toCfg R) (S := Interface.toCfg S) i h)

/-- An interface as an object of Paper III's `Cfg`. -/
abbrev of (R : Interface Sym) : InterfaceCfg Sym :=
  R

/-- **`Cfg(R, S) := Prog(R, S)`** (Paper III at main 556a49f3, Definition 8.1, LOG-125): the
morphisms of `Cfg` between two interfaces are those of Paper III's `Prog`. -/
noncomputable def homEquivProg (R S : InterfaceProg Sym) : (of R ⟶ of S) ≃ (R ⟶ S) :=
  InducedCategory.homEquiv.trans
    ((CalculusCfg.homEquiv R.toProg S.toProg).trans InducedCategory.homEquiv.symm)

/-- The identification of the morphisms keeps the series read in `Sym`. -/
theorem toSym_homEquivProg {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : of R ⟶ of S) :
    InterfaceProg.toSym i (homEquivProg R S f) = CfgSeries.toSeries (toSym i f) :=
  rfl

/-- The series at 1 on a set of signed symbols, read under the product: the same series. -/
def liesOnEquiv (H : Set (Sign × Sym)) :
    {σ : Series Sym // σ.LiesOn H} ≃ {σ : CfgSeries Sym // (CfgSeries.toSeries σ).LiesOn H} where
  toFun σ := ⟨CfgSeries.ofSeries σ.1, σ.2⟩
  invFun σ := ⟨CfgSeries.toSeries σ.1, σ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The morphisms `R → S` are Paper III's** (Paper III at main 556a49f3, Definition 8.1,
LOG-125, `Cfg(R, S) := Prog(R, S)`): for interfaces with no common symbol, the series over `Sym`
that lie on `R* ⊗ S`, with the signs of `R*` and of `S`. -/
noncomputable def homEquiv (R S : InterfaceCfg Sym) (h : Disjoint R.symbols S.symbols) :
    (R ⟶ S) ≃ {σ : CfgSeries Sym // (CfgSeries.toSeries σ).LiesOn (R.dual.signed ∪ S.signed)} :=
  (homEquivProg R S).trans ((InterfaceProg.homEquiv R S h).trans (liesOnEquiv _))

theorem homEquiv_apply (R S : InterfaceCfg Sym) (h : Disjoint R.symbols S.symbols)
    (f : R ⟶ S) : (homEquiv R S h f).1 = toSym (R.place S h) f :=
  rfl

/-- **The composite is Paper III's `Z' ∘ Z := E_S[Z · Z']`** (Paper III at main 556a49f3,
Definition 8.1, LOG-125): for interfaces with pairwise no common symbol, read in `Sym`. -/
theorem toSym_comp {R S Q : InterfaceCfg Sym}
    (hRS : Disjoint R.symbols S.symbols) (hRQ : Disjoint R.symbols Q.symbols)
    (hSQ : Disjoint S.symbols Q.symbols) (f : R ⟶ S) (g : S ⟶ Q) :
    toSym (R.place Q hRQ) (f ≫ g) =
      CfgSeries.expect S.symbols (toSym (R.place S hRS) f * toSym (S.place Q hSQ) g) := by
  have h := CalculusCfg.toSym_comp (R := Interface.toCfg R) (S := Interface.toCfg S)
    (Q := Interface.toCfg Q)
    (Embedding.subtype (· ∈ R.symbols)) (Embedding.subtype (· ∈ S.symbols))
    (Embedding.subtype (· ∈ Q.symbols)) (fun a b => (R.place S hRS).injective.ne Sum.inl_ne_inr)
    (fun a b => (R.place Q hRQ).injective.ne Sum.inl_ne_inr)
    (fun a b => (S.place Q hSQ).injective.ne Sum.inl_ne_inr) f.hom g.hom
  rw [← Interface.range_subtype S]
  exact h

/-! ## Identities -/

/-- **The identity is `e^{w_R}`** (Paper III at main 556a49f3, Definition 8.1, LOG-125,
`id_R := e^{w_R}`): the exponential of the sum `w_R` of the wires `[a^∓(y), a'^±(y)]` of `R`,
read in `Sym` with the codomain placed on a relabelled copy `a ↦ a'` of `R` with no symbol of
`R`. -/
theorem toSym_id (R : InterfaceCfg Sym) (c : R.symbols ↪ Sym)
    (hc : ∀ a b, Embedding.subtype (· ∈ R.symbols) a ≠ c b) :
    toSym (sumElimEmbedding (Embedding.subtype _) c hc) (𝟙 R) =
      CfgSeries.exp (CfgSeries.ofSeries
        (∑ a : R.symbols, CalculusProg.wireSeries (R.sign a) (a : Sym) (c a))) :=
  (congrArg (CalculusCfg.toSym (R := Interface.toCfg R) (S := Interface.toCfg R)
      (sumElimEmbedding (Embedding.subtype _) c hc))
        (CalculusCfg.exponential_id R.toProg).symm).trans
    ((CalculusCfg.toSym_exponential _ (𝟙 R.toProg)).trans
      (congrArg (fun σ => CfgSeries.exp (CfgSeries.ofSeries σ))
        (InterfaceProg.toSym_id (R := R) c hc)))

/-! ## Scalars -/

/-- The empty interface, as an object of `InterfaceCfg`. -/
abbrev empty : InterfaceCfg Sym :=
  Interface.empty

/-- **The scalars of `Cfg` are the series without literals** (Paper III at main 556a49f3,
Theorem 8.3 (2), LOG-127): the morphisms `I → I`, read in `Sym`. -/
noncomputable def scalarEquiv :
    ((empty : InterfaceCfg Sym) ⟶ empty) ≃
      {σ : CfgSeries Sym // (CfgSeries.toSeries σ).IsScalar} :=
  (homEquiv _ _ InterfaceProg.disjoint_empty_empty).trans
    (Equiv.subtypeEquivRight fun σ =>
      InterfaceProg.liesOn_empty_iff_isScalar (CfgSeries.toSeries σ))

theorem scalarEquiv_apply (s : (empty : InterfaceCfg Sym) ⟶ empty) :
    (scalarEquiv s).1 =
      toSym (Interface.place empty empty InterfaceProg.disjoint_empty_empty) s :=
  rfl

/-- **The scalars of `Cfg` are those of `Prog`** (Paper III at main 556a49f3, Theorem 8.3 (2),
LOG-127): a scalar of `Cfg` is a scalar of Paper III's `Prog`, with the same series. -/
theorem scalarEquiv_homEquivProg (s : (empty : InterfaceCfg Sym) ⟶ empty) :
    (InterfaceProg.scalarEquiv (homEquivProg _ _ s)).1 = CfgSeries.toSeries (scalarEquiv s).1 :=
  rfl

/-- **Scalars compose by the product** (Paper III at main 556a49f3, Theorem 8.3 (2), LOG-127):
`s' ∘ s = E_∅[s · s'] = s · s'`. -/
theorem scalarEquiv_comp (s t : (empty : InterfaceCfg Sym) ⟶ empty) :
    (scalarEquiv (s ≫ t)).1 = (scalarEquiv s).1 * (scalarEquiv t).1 := by
  rw [scalarEquiv_apply, scalarEquiv_apply, scalarEquiv_apply,
    toSym_comp InterfaceProg.disjoint_empty_empty InterfaceProg.disjoint_empty_empty
      InterfaceProg.disjoint_empty_empty,
    show ((empty : InterfaceCfg Sym).symbols : Set Sym) = ∅ from Finset.coe_empty,
    CfgSeries.expect_empty]

/-- **The identity of `I` is `[ ]`** (Paper III at main 556a49f3, Theorem 8.3 (2), LOG-127):
`id_I = [ ]`, the series of the empty configuration with the weight `1`. -/
theorem scalarEquiv_id : (scalarEquiv (𝟙 (empty : InterfaceCfg Sym))).1 = 1 := by
  rw [scalarEquiv_apply]
  refine (toSym_id (R := (empty : InterfaceCfg Sym)) (Embedding.subtype _)
    fun a => absurd a.2 (Finset.notMem_empty _)).trans ?_
  rw [Finset.sum_eq_zero fun a _ => absurd a.2 (Finset.notMem_empty _), CfgSeries.ofSeries_zero,
    CfgSeries.exp_zero]

end InterfaceCfg

/-! ## The symmetric monoidal structure and the duals -/

namespace Interface

variable {Sym : Type u}

/-- The relabelling of `R ⊗ S` onto the sum of the finite types of symbols of `R` and `S`, in Cfg
of the calculus. -/
noncomputable def tensorRelabellingCfg [Infinite Sym] (R S : Interface Sym) :
    Prog.Relabelling (R.tensor S).toCfg (R.toCfg ⊗ S.toCfg) :=
  CalculusProg.relabellingToCfg (R.tensorRelabelling S)

/-- The relabelling of the unit of Cfg of the calculus onto the empty interface. -/
noncomputable def emptyRelabellingCfg :
    Prog.Relabelling (Prog.unit : CalculusCfg Sym) (Interface.empty : Interface Sym).toCfg :=
  CalculusProg.relabellingToCfg Interface.emptyRelabelling

end Interface

namespace InterfaceCfg

variable {Sym : Type u} [Infinite Sym]

/-- The wires from the tensor product of Cfg of the calculus to the tensor product of
interfaces. -/
noncomputable def μIso (R S : InterfaceCfg Sym) :
    toCalculus.obj R ⊗ toCalculus.obj S ≅ (Interface.tensor R S).toCfg :=
  Prog.wiresIso (Interface.tensorRelabellingCfg R S).symm

/-- The wires from the unit of Cfg of the calculus to the empty interface. -/
noncomputable def εIso : 𝟙_ (CalculusCfg Sym) ≅ (Interface.empty : Interface Sym).toCfg :=
  Prog.wiresIso Interface.emptyRelabellingCfg

/-- The monoidal data of Paper III's `Cfg`: the tensor product of interfaces, the empty
interface, and on morphisms the tensor product of Cfg of the calculus, read through the wires
`μIso`. -/
noncomputable instance monoidalStruct : MonoidalCategoryStruct (InterfaceCfg Sym) where
  tensorObj R S := Interface.tensor R S
  whiskerLeft R _ _ g :=
    InducedCategory.homMk ((μIso _ _).inv ≫ (toCalculus.obj R ◁ g.hom) ≫ (μIso _ _).hom)
  whiskerRight f S :=
    InducedCategory.homMk ((μIso _ _).inv ≫ (f.hom ▷ toCalculus.obj S) ≫ (μIso _ _).hom)
  tensorHom f g := InducedCategory.homMk ((μIso _ _).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (μIso _ _).hom)
  tensorUnit := Interface.empty
  associator _ _ _ := InducedCategory.isoMk ((((μIso _ _).symm ≪≫
    ((μIso _ _).symm ⊗ᵢ Iso.refl _)) ≪≫ α_ _ _ _ ≪≫ ((Iso.refl _ ⊗ᵢ μIso _ _) ≪≫ μIso _ _)))
  leftUnitor R := InducedCategory.isoMk (((μIso _ _).symm ≪≫ (εIso.symm ⊗ᵢ Iso.refl _)) ≪≫
    λ_ (toCalculus.obj R))
  rightUnitor R := InducedCategory.isoMk (((μIso _ _).symm ≪≫ (Iso.refl _ ⊗ᵢ εIso.symm)) ≪≫
    ρ_ (toCalculus.obj R))

/-- The functor to Cfg of the calculus carries the monoidal data. -/
noncomputable def inducingData : Monoidal.InducingFunctorData (toCalculus (Sym := Sym)) where
  μIso := μIso
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := εIso
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

/-- **Paper III's `Cfg` is monoidal** (Paper III at main 556a49f3, Theorem 8.3 (1), LOG-127), with
the tensor product of interfaces, `Z ⊗ Z' := Z · Z'` and the unit `I := ∅`. -/
noncomputable instance monoidalCategory : MonoidalCategory (InterfaceCfg Sym) :=
  Monoidal.induced toCalculus inducingData

/-- The functor to Cfg of the calculus is monoidal. -/
noncomputable instance toCalculusMonoidal : (toCalculus (Sym := Sym)).Monoidal :=
  Monoidal.fromInducedMonoidal toCalculus inducingData

/-- **Paper III's `Cfg` is symmetric monoidal** (Paper III at main 556a49f3, Theorem 8.3 (1),
LOG-127): its symmetry is that of Cfg of the calculus, made of wires. -/
noncomputable instance symmetricCategory : SymmetricCategory (InterfaceCfg Sym) :=
  SymmetricCategory.ofFullyFaithful toCalculus

/-- The dual `R*` of an interface, as an object of `InterfaceCfg`. -/
abbrev dual (R : InterfaceCfg Sym) : InterfaceCfg Sym :=
  Interface.dual R

/-- The cup and cap of `R` and `R*`, those of Cfg of the calculus. -/
noncomputable instance exactPairingDual (R : InterfaceCfg Sym) : ExactPairing R R.dual :=
  haveI : ExactPairing (toCalculus.obj R) (toCalculus.obj R.dual) :=
    Prog.exactPairingDual (Interface.toCfg R)
  ExactPairing.ofFullyFaithful toCalculus R R.dual

/-- The cup and cap of `R*` and `R`, those of Cfg of the calculus. -/
noncomputable instance exactPairingOfDual (R : InterfaceCfg Sym) : ExactPairing R.dual R :=
  haveI : ExactPairing (toCalculus.obj R.dual) (toCalculus.obj R) :=
    Prog.exactPairingOfDual (Interface.toCfg R)
  ExactPairing.ofFullyFaithful toCalculus R.dual R

/-- `R*` is a right dual of `R`. -/
noncomputable instance (R : InterfaceCfg Sym) : HasRightDual R :=
  ⟨R.dual⟩

/-- `R*` is a left dual of `R`. -/
noncomputable instance (R : InterfaceCfg Sym) : HasLeftDual R :=
  ⟨R.dual⟩

/-- **Paper III's `Cfg` is compact closed** (Paper III at main 556a49f3, Theorem 8.3 (1),
LOG-127): every interface `R` has `R*` as its dual on both sides, with cup and cap the wires of
Cfg of the calculus. -/
noncomputable instance rigidCategory : RigidCategory (InterfaceCfg Sym) := {}

theorem rightDual_eq (R : InterfaceCfg Sym) : HasRightDual.rightDual R = R.dual :=
  rfl

theorem leftDual_eq (R : InterfaceCfg Sym) : HasLeftDual.leftDual R = R.dual :=
  rfl

/-- **Paper III's `Cfg` is monoidal closed**, by its left duals: the internal hom from `R` to `S`
is `R* ⊗ S` (`ihom_obj`). -/
noncomputable instance monoidalClosed : MonoidalClosed (InterfaceCfg Sym) :=
  monoidalClosedOfLeftRigidCategory _

theorem ihom_obj (R S : InterfaceCfg Sym) : (ihom R).obj S = R.dual ⊗ S :=
  rfl

/-! ## The equivalence with Cfg of the calculus -/

/-- Every finite type of signed ports is, up to wires, an interface in `Sym`, for `Sym`
infinite. -/
instance toCalculus_essSurj : (toCalculus (Sym := Sym)).EssSurj where
  mem_essImage P := by
    obtain ⟨e, -⟩ := Interface.exists_embedding_avoid P.ports (∅ : Finset Sym)
    exact ⟨Interface.ofEmbedding e P.sign,
      ⟨Prog.wiresIso (CalculusProg.relabellingToCfg (Interface.ofEmbeddingRelabelling e P.sign))⟩⟩

instance toCalculus_isEquivalence : (toCalculus (Sym := Sym)).IsEquivalence where

/-- **Paper III's `Cfg` is equivalent to Cfg of the calculus**, for `Sym` infinite, by a
monoidal functor: an interface in `Sym` is a finite type of signed ports, and every finite type
of signed ports is placed in `Sym` by relabelled copies. -/
noncomputable def equivalence : InterfaceCfg Sym ≌ CalculusCfg Sym :=
  (toCalculus (Sym := Sym)).asEquivalence

/-! ## Theorem 8.3 (1) for the paper's own interfaces, read in `Sym` -/

theorem tensorObj_eq (R S : InterfaceCfg Sym) : R ⊗ S = Interface.tensor R S :=
  rfl

theorem tensorUnit_eq : 𝟙_ (InterfaceCfg Sym) = empty :=
  rfl

/-- **The tensor of morphisms is their product, along any placement** (Paper III at main
53df42cb, Definition 8.1, LOG-125, `Z ⊗ Z' := Z · Z'`), for the tensor product of interfaces,
read in `Sym` along any placement `i` of `R ⊗ S` and `R' ⊗ S'`: `f` and `g` are read along the
placements that `i` gives their symbols through the relabellings of `R ⊗ S` and `R' ⊗ S'` onto
the sums of their symbols (`Interface.tensorRelabelling`). The interfaces may share symbols, as
`R` and `R'` do for a morphism `φ : R → R`. -/
theorem toSym_tensorHom {R S R' S' : InterfaceCfg Sym}
    (i : (R ⊗ S).symbols ⊕ (R' ⊗ S').symbols ↪ Sym) (f : R ⟶ R') (g : S ⟶ S') :
    toSym i (f ⊗ₘ g) =
      toSym ((Embedding.sumMap Embedding.inl Embedding.inl).trans
          ((Embedding.sumMap (Interface.tensorRelabelling R S).toEquiv.symm.toEmbedding
            (Interface.tensorRelabelling R' S').toEquiv.symm.toEmbedding).trans i)) f *
        toSym ((Embedding.sumMap Embedding.inr Embedding.inr).trans
          ((Embedding.sumMap (Interface.tensorRelabelling R S).toEquiv.symm.toEmbedding
            (Interface.tensorRelabelling R' S').toEquiv.symm.toEmbedding).trans i)) g := by
  have hfg : (f ⊗ₘ g).hom = (Prog.wires (Interface.tensorRelabellingCfg R S).symm.symm ≫
      (f.hom ⊗ₘ g.hom) ≫ Prog.wires (Interface.tensorRelabellingCfg R' S').symm :
        (Interface.tensor R S).toCfg ⟶ (Interface.tensor R' S').toCfg) :=
    rfl
  unfold toSym
  refine (congrArg (CalculusCfg.toSym _) hfg).trans ?_
  refine (CalculusCfg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusCfg.toSym_comp_wires _ _ _).trans ?_
  refine (CalculusCfg.toSym_tensorHom _ f.hom g.hom).trans ?_
  congr 1
  · refine CalculusCfg.toSym_congr (fun x => ?_) _
    rcases x with a | a <;> rfl
  · refine CalculusCfg.toSym_congr (fun x => ?_) _
    rcases x with c | c <;> rfl

/-- **The tensor of morphisms is their product** (Paper III at main 556a49f3, Definition 8.1,
LOG-125, `Z ⊗ Z' := Z · Z'`), for the tensor product of interfaces, with `R`, `S`, `R'` and `S'`
with pairwise no common symbol, read in `Sym`. -/
theorem toSym_tensorHom_of_disjoint {R S R' S' : InterfaceCfg Sym}
    (hRS : Disjoint R.symbols S.symbols) (hRS' : Disjoint R'.symbols S'.symbols)
    (hRR' : Disjoint R.symbols R'.symbols) (hSS' : Disjoint S.symbols S'.symbols)
    (h : Disjoint (Interface.tensor R S).symbols (Interface.tensor R' S').symbols)
    (f : R ⟶ R') (g : S ⟶ S') :
    toSym (Interface.place (Interface.tensor R S) (Interface.tensor R' S') h) (f ⊗ₘ g) =
      toSym (R.place R' hRR') f * toSym (S.place S' hSS') g := by
  have hfg : (f ⊗ₘ g).hom = (Prog.wires (Interface.tensorRelabellingCfg R S).symm.symm ≫
      (f.hom ⊗ₘ g.hom) ≫ Prog.wires (Interface.tensorRelabellingCfg R' S').symm :
        (Interface.tensor R S).toCfg ⟶ (Interface.tensor R' S').toCfg) :=
    rfl
  unfold toSym
  refine (congrArg (CalculusCfg.toSym _) hfg).trans ?_
  refine (CalculusCfg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusCfg.toSym_comp_wires _ _ _).trans ?_
  refine (CalculusCfg.toSym_tensorHom _ f.hom g.hom).trans ?_
  congr 1
  · refine CalculusCfg.toSym_congr (fun x => ?_) _
    rcases x with a | a <;> rfl
  · refine CalculusCfg.toSym_congr (fun x => ?_) _
    rcases x with c | c
    · exact Interface.copy_of_disjoint hRS c
    · exact Interface.copy_of_disjoint hRS' c

/-- **The unit of the duality is made of the wires of `id_R`** (Paper III at main 556a49f3,
Theorem 8.3 (1), LOG-127): `cup_R : I → R* ⊗ R`, read in `Sym`, is `id_R = e^{w_R}` read with its
codomain on the copy of `R` in `R* ⊗ R`. -/
theorem toSym_cup (R : InterfaceCfg Sym) :
    toSym (Interface.place Interface.empty (Interface.tensor R.dual R)
        (Interface.disjoint_empty_left _)) (η_ R.dual R) =
      toSym (sumElimEmbedding (Embedding.subtype (· ∈ R.symbols)) (Interface.copy R.dual R)
        fun a b hab => Interface.copy_notMem R.dual R b (hab ▸ a.2)) (𝟙 R) := by
  have hη : (η_ R.dual R).hom = (Prog.wires Interface.emptyRelabellingCfg.symm ≫
      Prog.coevaluation (Prog.Pairing.ofDual (Interface.toCfg R)) ≫
      Prog.wires (Interface.tensorRelabellingCfg R.dual R).symm :
        (Interface.empty : Interface Sym).toCfg ⟶ (Interface.tensor R.dual R).toCfg) :=
    toCalculus.map_preimage _
  unfold toSym
  refine (congrArg (CalculusCfg.toSym _) hη).trans ?_
  refine (CalculusCfg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusCfg.toSym_comp_wires _ _ _).trans ?_
  refine (CalculusCfg.toSym_coevaluation_ofDual _ _).trans ?_
  refine CalculusCfg.toSym_congr (fun x => ?_) _
  rcases x with a | a <;> rfl

/-- **The counit of the duality is made of the wires of `id_R`** (Paper III at main 556a49f3,
Theorem 8.3 (1), LOG-127): `cap_R : R ⊗ R* → I`, read in `Sym`, is `id_R = e^{w_R}` read with
its codomain on the copy of `R*` in `R ⊗ R*`. -/
theorem toSym_cap (R : InterfaceCfg Sym) :
    toSym (Interface.place (Interface.tensor R R.dual) Interface.empty
        (Interface.disjoint_empty_right _)) (ε_ R.dual R) =
      toSym (R := R) (S := R) (sumElimEmbedding (Embedding.subtype (· ∈ R.symbols))
        (Interface.copy R R.dual) fun a b hab => Interface.copy_notMem R R.dual b (hab ▸ a.2))
        (𝟙 R) := by
  have hε : (ε_ R.dual R).hom = (Prog.wires (Interface.tensorRelabellingCfg R R.dual).symm.symm ≫
      Prog.evaluation (Prog.Pairing.ofDual (Interface.toCfg R)) ≫
      Prog.wires Interface.emptyRelabellingCfg :
        (Interface.tensor R R.dual).toCfg ⟶ (Interface.empty : Interface Sym).toCfg) :=
    toCalculus.map_preimage _
  unfold toSym
  refine (congrArg (CalculusCfg.toSym _) hε).trans ?_
  refine (CalculusCfg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusCfg.toSym_comp_wires _ _ _).trans ?_
  refine (CalculusCfg.toSym_evaluation_ofDual _ _).trans ?_
  refine CalculusCfg.toSym_congr (fun x => ?_) _
  rcases x with a | a <;> rfl

end InterfaceCfg

/-! ## The exponential -/

namespace InterfaceProg

variable {Sym : Type u}

/-- An interface as an object of Paper III's `Prog`. -/
abbrev of (R : Interface Sym) : InterfaceProg Sym :=
  R

end InterfaceProg

namespace InterfaceCfg

variable {Sym : Type u}

/-- **The exponential** of a morphism `f` of Paper III's `Prog`: the morphism `e^f` of `Cfg`
between the same interfaces (Paper III at main 556a49f3, Definition 8.1, LOG-125). -/
noncomputable def exponential {R S : InterfaceProg Sym} (f : R ⟶ S) : of R ⟶ of S :=
  InducedCategory.homMk (CalculusCfg.exponential f.hom)

/-- **The exponential, read in `Sym`**: `e^f` is the exponential, under the product, of the
series of `f`. -/
theorem toSym_exponential {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : R ⟶ S) :
    toSym (R := of R) (S := of S) i (exponential f) =
      CfgSeries.exp (CfgSeries.ofSeries (InterfaceProg.toSym i f)) :=
  CalculusCfg.toSym_exponential (R := Interface.toProg R) (S := Interface.toProg S) i f.hom

/-- **`e^{w_R} = id_R`** (Paper III at main 556a49f3, Theorem 8.3 (3), LOG-127). -/
theorem exponential_id (R : InterfaceProg Sym) : exponential (𝟙 R) = 𝟙 (of R) :=
  InducedCategory.hom_ext (CalculusCfg.exponential_id (Interface.toProg R))

/-- **`e^{f + h} = e^f ⊗ e^h`** (Paper III at main 556a49f3, Theorem 8.3 (3), LOG-127), on the
tensor product of interfaces. -/
theorem exponential_tensorHom [Infinite Sym] {R S R' S' : InterfaceProg Sym} (f : R ⟶ S)
    (g : R' ⟶ S') :
    exponential (f ⊗ₘ g) = (exponential f ⊗ₘ exponential g : of R ⊗ of R' ⟶ of S ⊗ of S') := by
  apply InducedCategory.hom_ext
  show CalculusCfg.exponential (Prog.wires (Interface.tensorRelabelling R R').symm.symm ≫
      (f.hom ⊗ₘ g.hom) ≫ Prog.wires (Interface.tensorRelabelling S S').symm) =
    Prog.wires (Interface.tensorRelabellingCfg R R').symm.symm ≫
      (CalculusCfg.exponential f.hom ⊗ₘ CalculusCfg.exponential g.hom) ≫
        Prog.wires (Interface.tensorRelabellingCfg S S').symm
  rw [CalculusCfg.exponential_wires_comp, CalculusCfg.exponential_comp_wires,
    CalculusCfg.exponential_tensorHom]
  rfl

/-! ### The structure maps -/

/-- A morphism of Paper III's `Prog` made of wires has the wires of the same relabelling as its
exponential. -/
theorem exponential_of_hom_eq_wires {R S : InterfaceProg Sym} {f : R ⟶ S} {g : of R ⟶ of S}
    {e : Prog.Relabelling (Interface.toProg R) (Interface.toProg S)}
    {e' : Prog.Relabelling (Interface.toCfg R) (Interface.toCfg S)} (hf : f.hom = Prog.wires e)
    (hg : g.hom = Prog.wires e') (h : ∀ a, e.toEquiv a = e'.toEquiv a) : exponential f = g :=
  InducedCategory.hom_ext ((congrArg CalculusCfg.exponential hf).trans
    ((CalculusCfg.exponential_wires e).trans
      ((Prog.wires_congr (e := CalculusProg.relabellingToCfg e) (e' := e') h).trans hg.symm)))

/-- The exponential of a morphism of Paper III's `Prog` that is a morphism `m` of Prog of the
calculus between two wires: the same wires around the exponential of `m`. -/
theorem exponential_of_hom_eq {R S : InterfaceProg Sym} {f : R ⟶ S} {g : of R ⟶ of S}
    {X Y : CalculusProg Sym} (e : Prog.Relabelling (Interface.toProg R) X) (m : X ⟶ Y)
    (e' : Prog.Relabelling Y (Interface.toProg S)) (m' : X.toCfg ⟶ Y.toCfg)
    (hf : f.hom = Prog.wires e ≫ m ≫ Prog.wires e')
    (hg : g.hom = Prog.wires (CalculusProg.relabellingToCfg e) ≫ m' ≫
      Prog.wires (CalculusProg.relabellingToCfg e'))
    (hm : CalculusCfg.exponential m = m') : exponential f = g := by
  apply InducedCategory.hom_ext
  rw [hg]
  show CalculusCfg.exponential f.hom = _
  rw [hf, CalculusCfg.exponential_wires_comp, CalculusCfg.exponential_comp_wires, hm]

section Structure

variable [Infinite Sym]

/-- The exponential of the associator of `Prog` is the associator of `Cfg`. -/
theorem exponential_associator_hom (R S Q : InterfaceProg Sym) :
    exponential (α_ R S Q).hom = (α_ (of R) (of S) (of Q)).hom := by
  have hP := (InterfaceProg.inducingData (Sym := Sym)).associator_eq R S Q
  have hC := (inducingData (Sym := Sym)).associator_eq (of R) (of S) (of Q)
  simp only [inducedFunctor_map, InterfaceProg.inducingData, inducingData, Iso.trans_hom,
    Iso.symm_hom, tensorIso_hom, Iso.refl_hom, InterfaceProg.μIso, μIso, Prog.wiresIso_hom,
    Prog.wiresIso_inv, Prog.tensorHom_def', Prog.associator_hom_def, Prog.tensorHom_wires_id,
    Prog.tensorHom_id_wires, Prog.wires_comp_wires] at hP hC
  exact exponential_of_hom_eq_wires hP hC fun _ => rfl

/-- The exponential of the inverse associator of `Prog` is that of `Cfg`. -/
theorem exponential_associator_inv (R S Q : InterfaceProg Sym) :
    exponential (α_ R S Q).inv = (α_ (of R) (of S) (of Q)).inv := by
  have hP : (α_ R S Q).inv.hom = ((((InterfaceProg.μIso _ _).symm ≪≫
      ((InterfaceProg.μIso _ _).symm ⊗ᵢ Iso.refl _)) ≪≫ α_ _ _ _ ≪≫
        ((Iso.refl _ ⊗ᵢ InterfaceProg.μIso _ _) ≪≫ InterfaceProg.μIso _ _))).inv := rfl
  have hC : (α_ (of R) (of S) (of Q)).inv.hom = ((((μIso _ _).symm ≪≫
      ((μIso _ _).symm ⊗ᵢ Iso.refl _)) ≪≫ α_ _ _ _ ≪≫
        ((Iso.refl _ ⊗ᵢ μIso _ _) ≪≫ μIso _ _))).inv := rfl
  simp only [Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Iso.refl_inv, InterfaceProg.μIso, μIso,
    Prog.wiresIso_hom, Prog.wiresIso_inv, Prog.tensorHom_def', Prog.associator_inv_def,
    Prog.tensorHom_wires_id, Prog.tensorHom_id_wires, Prog.wires_comp_wires] at hP hC
  exact exponential_of_hom_eq_wires hP hC fun _ => rfl

/-- The exponential of the left unitor of `Prog` is the left unitor of `Cfg`. -/
theorem exponential_leftUnitor_hom (R : InterfaceProg Sym) :
    exponential (λ_ R).hom = (λ_ (of R)).hom := by
  have hP := (InterfaceProg.inducingData (Sym := Sym)).leftUnitor_eq R
  have hC := (inducingData (Sym := Sym)).leftUnitor_eq (of R)
  simp only [inducedFunctor_map, InterfaceProg.inducingData, inducingData, Iso.trans_hom,
    Iso.symm_hom, tensorIso_hom, Iso.refl_hom, InterfaceProg.μIso, μIso, InterfaceProg.εIso,
    εIso, Prog.wiresIso_inv, Prog.tensorHom_def', Prog.leftUnitor_hom_def,
    Prog.tensorHom_wires_id, Prog.wires_comp_wires] at hP hC
  exact exponential_of_hom_eq_wires hP hC fun _ => rfl

/-- The exponential of the inverse left unitor of `Prog` is that of `Cfg`. -/
theorem exponential_leftUnitor_inv (R : InterfaceProg Sym) :
    exponential (λ_ R).inv = (λ_ (of R)).inv := by
  have hP : (λ_ R).inv.hom = (((InterfaceProg.μIso _ _).symm ≪≫
      (InterfaceProg.εIso.symm ⊗ᵢ Iso.refl _)) ≪≫ λ_ (InterfaceProg.toCalculus.obj R)).inv := rfl
  have hC : (λ_ (of R)).inv.hom = (((μIso _ _).symm ≪≫ (εIso.symm ⊗ᵢ Iso.refl _)) ≪≫
      λ_ (toCalculus.obj (of R))).inv := rfl
  simp only [Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Iso.refl_inv, InterfaceProg.μIso, μIso,
    InterfaceProg.εIso, εIso, Prog.wiresIso_hom, Prog.tensorHom_def', Prog.leftUnitor_inv_def,
    Prog.tensorHom_wires_id, Prog.wires_comp_wires] at hP hC
  exact exponential_of_hom_eq_wires hP hC fun _ => rfl

/-- The exponential of the right unitor of `Prog` is the right unitor of `Cfg`. -/
theorem exponential_rightUnitor_hom (R : InterfaceProg Sym) :
    exponential (ρ_ R).hom = (ρ_ (of R)).hom := by
  have hP := (InterfaceProg.inducingData (Sym := Sym)).rightUnitor_eq R
  have hC := (inducingData (Sym := Sym)).rightUnitor_eq (of R)
  simp only [inducedFunctor_map, InterfaceProg.inducingData, inducingData, Iso.trans_hom,
    Iso.symm_hom, tensorIso_hom, Iso.refl_hom, InterfaceProg.μIso, μIso, InterfaceProg.εIso,
    εIso, Prog.wiresIso_inv, Prog.tensorHom_def', Prog.rightUnitor_hom_def,
    Prog.tensorHom_id_wires, Prog.wires_comp_wires] at hP hC
  exact exponential_of_hom_eq_wires hP hC fun _ => rfl

/-- The exponential of the inverse right unitor of `Prog` is that of `Cfg`. -/
theorem exponential_rightUnitor_inv (R : InterfaceProg Sym) :
    exponential (ρ_ R).inv = (ρ_ (of R)).inv := by
  have hP : (ρ_ R).inv.hom = (((InterfaceProg.μIso _ _).symm ≪≫
      (Iso.refl _ ⊗ᵢ InterfaceProg.εIso.symm)) ≪≫ ρ_ (InterfaceProg.toCalculus.obj R)).inv := rfl
  have hC : (ρ_ (of R)).inv.hom = (((μIso _ _).symm ≪≫ (Iso.refl _ ⊗ᵢ εIso.symm)) ≪≫
      ρ_ (toCalculus.obj (of R))).inv := rfl
  simp only [Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Iso.refl_inv, InterfaceProg.μIso, μIso,
    InterfaceProg.εIso, εIso, Prog.wiresIso_hom, Prog.tensorHom_def', Prog.rightUnitor_inv_def,
    Prog.tensorHom_id_wires, Prog.wires_comp_wires] at hP hC
  exact exponential_of_hom_eq_wires hP hC fun _ => rfl

/-- The exponential of the symmetry of `Prog` is the symmetry of `Cfg`. -/
theorem exponential_braiding_hom (R S : InterfaceProg Sym) :
    exponential (β_ R S).hom = (β_ (of R) (of S)).hom := by
  have hP : (β_ R S).hom.hom = Prog.wires (Interface.tensorRelabelling R S).symm.symm ≫
      (Prog.wires (Prog.Relabelling.swap (Interface.toProg R) (Interface.toProg S)) ≫
        Prog.wires (Interface.tensorRelabelling S R).symm) :=
    InterfaceProg.toCalculus.map_preimage _
  have hC : (β_ (of R) (of S)).hom.hom =
      Prog.wires (Interface.tensorRelabellingCfg R S).symm.symm ≫
        (Prog.wires (Prog.Relabelling.swap (Interface.toCfg R) (Interface.toCfg S)) ≫
          Prog.wires (Interface.tensorRelabellingCfg S R).symm) :=
    toCalculus.map_preimage _
  rw [Prog.wires_comp_wires, Prog.wires_comp_wires] at hP hC
  exact exponential_of_hom_eq_wires hP hC fun _ => rfl

/-- The exponential of the cup `I → R ⊗ R*` of `Prog` is the cup of `Cfg`. -/
theorem exponential_coevaluation_dual (R : InterfaceProg Sym) :
    exponential (η_ R R.dual) = η_ (of R) (of R).dual :=
  exponential_of_hom_eq Interface.emptyRelabelling.symm
    (Prog.coevaluation (Prog.Pairing.toDual (Interface.toProg R)))
    (Interface.tensorRelabelling R R.dual).symm _ (InterfaceProg.toCalculus.map_preimage _)
    (toCalculus.map_preimage _) (CalculusCfg.exponential_coevaluation _)

/-- The exponential of the cap `R* ⊗ R → I` of `Prog` is the cap of `Cfg`. -/
theorem exponential_evaluation_dual (R : InterfaceProg Sym) :
    exponential (ε_ R R.dual) = ε_ (of R) (of R).dual :=
  exponential_of_hom_eq (Interface.tensorRelabelling R.dual R).symm.symm
    (Prog.evaluation (Prog.Pairing.toDual (Interface.toProg R)))
    Interface.emptyRelabelling _ (InterfaceProg.toCalculus.map_preimage _)
    (toCalculus.map_preimage _) (CalculusCfg.exponential_evaluation _)

/-- The exponential of the cup `I → R* ⊗ R` of `Prog` is the cup of `Cfg`. -/
theorem exponential_coevaluation_ofDual (R : InterfaceProg Sym) :
    exponential (η_ R.dual R) = η_ (of R).dual (of R) :=
  exponential_of_hom_eq Interface.emptyRelabelling.symm
    (Prog.coevaluation (Prog.Pairing.ofDual (Interface.toProg R)))
    (Interface.tensorRelabelling R.dual R).symm _ (InterfaceProg.toCalculus.map_preimage _)
    (toCalculus.map_preimage _) (CalculusCfg.exponential_coevaluation _)

/-- The exponential of the cap `R ⊗ R* → I` of `Prog` is the cap of `Cfg`. -/
theorem exponential_evaluation_ofDual (R : InterfaceProg Sym) :
    exponential (ε_ R.dual R) = ε_ (of R).dual (of R) :=
  exponential_of_hom_eq (Interface.tensorRelabelling R R.dual).symm.symm
    (Prog.evaluation (Prog.Pairing.ofDual (Interface.toProg R)))
    Interface.emptyRelabelling _ (InterfaceProg.toCalculus.map_preimage _)
    (toCalculus.map_preimage _) (CalculusCfg.exponential_evaluation _)

/-- **The structure maps of Paper III's `Cfg` are the exponentials of those of its `Prog`**
(Paper III at main 556a49f3, Theorem 8.3 (1), LOG-127), on the paper's interfaces in `Sym`: the
identities, the associativity, unit and symmetry isomorphisms and their inverses, and the units
and counits of the duals `R*` on both sides. -/
theorem exponential_structure (R S Q : InterfaceProg Sym) :
    exponential (𝟙 R) = 𝟙 (of R) ∧
      exponential (α_ R S Q).hom = (α_ (of R) (of S) (of Q)).hom ∧
      exponential (α_ R S Q).inv = (α_ (of R) (of S) (of Q)).inv ∧
      exponential (λ_ R).hom = (λ_ (of R)).hom ∧ exponential (λ_ R).inv = (λ_ (of R)).inv ∧
      exponential (ρ_ R).hom = (ρ_ (of R)).hom ∧ exponential (ρ_ R).inv = (ρ_ (of R)).inv ∧
      exponential (β_ R S).hom = (β_ (of R) (of S)).hom ∧
      exponential (η_ R R.dual) = η_ (of R) (of R).dual ∧
      exponential (ε_ R R.dual) = ε_ (of R) (of R).dual ∧
      exponential (η_ R.dual R) = η_ (of R).dual (of R) ∧
      exponential (ε_ R.dual R) = ε_ (of R).dual (of R) :=
  ⟨exponential_id R, exponential_associator_hom R S Q, exponential_associator_inv R S Q,
    exponential_leftUnitor_hom R, exponential_leftUnitor_inv R, exponential_rightUnitor_hom R,
    exponential_rightUnitor_inv R, exponential_braiding_hom R S, exponential_coevaluation_dual R,
    exponential_evaluation_dual R, exponential_coevaluation_ofDual R,
    exponential_evaluation_ofDual R⟩

end Structure

end InterfaceCfg

/-! ## Sums and multiples -/

namespace InterfaceCfg

variable {Sym : Type u} {R S Q : InterfaceCfg Sym}

/-- **The sum of a family of morphisms** (Paper III at main 556a49f3, Theorem 8.3 (2), LOG-127),
also infinite: read in `Sym`, the sum of their series (`toSym_sum`). -/
noncomputable def sum {ι : Type*} (f : ι → (R ⟶ S)) : R ⟶ S :=
  InducedCategory.homMk (CalculusCfg.sum fun i => (f i).hom)

/-- **The multiple** of a morphism by a number in `[0, ∞]` (Theorem 8.3 (2)). -/
noncomputable def smul (c : ℝ≥0∞) (f : R ⟶ S) : R ⟶ S :=
  InducedCategory.homMk (CalculusCfg.smul c f.hom)

/-- **The zero morphism** (Theorem 8.3 (2)): the zero series, the empty sum. -/
noncomputable def zero (R S : InterfaceCfg Sym) : R ⟶ S :=
  InducedCategory.homMk (CalculusCfg.zero _ _)

/-- A sum of morphisms, read in `Sym`, is the sum of their readings. -/
theorem toSym_sum {ι : Type*} (i : R.symbols ⊕ S.symbols ↪ Sym) (f : ι → (R ⟶ S)) :
    toSym i (sum f) = ∑' j, toSym i (f j) :=
  CalculusCfg.toSym_sum (R := Interface.toCfg R) (S := Interface.toCfg S) i fun j => (f j).hom

/-- A multiple of a morphism, read in `Sym`, is the multiple of its reading. -/
theorem toSym_smul (i : R.symbols ⊕ S.symbols ↪ Sym) (c : ℝ≥0∞) (f : R ⟶ S) :
    toSym i (smul c f) = c • toSym i f :=
  CalculusCfg.toSym_smul (R := Interface.toCfg R) (S := Interface.toCfg S) i c f.hom

/-- The zero morphism, read in `Sym`, is the zero series. -/
theorem toSym_zero (i : R.symbols ⊕ S.symbols ↪ Sym) : toSym i (zero R S) = 0 :=
  CalculusCfg.toSym_zero (R := Interface.toCfg R) (S := Interface.toCfg S) i

/-- Composition keeps sums in its second argument. -/
theorem comp_sum {ι : Type*} (f : R ⟶ S) (g : ι → (S ⟶ Q)) :
    f ≫ sum g = sum fun i => f ≫ g i :=
  InducedCategory.hom_ext (CalculusCfg.comp_sum f.hom fun i => (g i).hom)

/-- Composition keeps sums in its first argument. -/
theorem sum_comp {ι : Type*} (f : ι → (R ⟶ S)) (g : S ⟶ Q) :
    sum f ≫ g = sum fun i => f i ≫ g :=
  InducedCategory.hom_ext (CalculusCfg.sum_comp (fun i => (f i).hom) g.hom)

/-- Composition keeps multiples in its second argument. -/
theorem comp_smul (c : ℝ≥0∞) (f : R ⟶ S) (g : S ⟶ Q) : f ≫ smul c g = smul c (f ≫ g) :=
  InducedCategory.hom_ext (CalculusCfg.comp_smul c f.hom g.hom)

/-- Composition keeps multiples in its first argument. -/
theorem smul_comp (c : ℝ≥0∞) (f : R ⟶ S) (g : S ⟶ Q) : smul c f ≫ g = smul c (f ≫ g) :=
  InducedCategory.hom_ext (CalculusCfg.smul_comp c f.hom g.hom)

/-- **The zero series is a zero morphism** (Theorem 8.3 (2), `Z ∘ 0 = 0`). -/
theorem comp_zero (f : R ⟶ S) : f ≫ zero S Q = zero R Q :=
  InducedCategory.hom_ext (CalculusCfg.comp_zero f.hom)

/-- **The zero series is a zero morphism** (Theorem 8.3 (2), `0 ∘ Z = 0`). -/
theorem zero_comp (g : S ⟶ Q) : zero R S ≫ g = zero R Q :=
  InducedCategory.hom_ext (CalculusCfg.zero_comp g.hom)

section Tensor

variable [Infinite Sym] {R S R' S' : InterfaceCfg Sym}

/-- The tensor product keeps sums in its second argument. -/
theorem tensorHom_sum {ι : Type*} (f : R ⟶ S) (g : ι → (R' ⟶ S')) :
    f ⊗ₘ sum g = sum fun i => f ⊗ₘ g i := by
  apply InducedCategory.hom_ext
  show (μIso _ _).inv ≫ (f.hom ⊗ₘ CalculusCfg.sum fun i => (g i).hom) ≫ (μIso _ _).hom =
    CalculusCfg.sum fun i => (μIso _ _).inv ≫ (f.hom ⊗ₘ (g i).hom) ≫ (μIso _ _).hom
  rw [CalculusCfg.tensorHom_sum, CalculusCfg.sum_comp, CalculusCfg.comp_sum]

/-- The tensor product keeps sums in its first argument. -/
theorem sum_tensorHom {ι : Type*} (f : ι → (R ⟶ S)) (g : R' ⟶ S') :
    sum f ⊗ₘ g = sum fun i => f i ⊗ₘ g := by
  apply InducedCategory.hom_ext
  show (μIso _ _).inv ≫ ((CalculusCfg.sum fun i => (f i).hom) ⊗ₘ g.hom) ≫ (μIso _ _).hom =
    CalculusCfg.sum fun i => (μIso _ _).inv ≫ ((f i).hom ⊗ₘ g.hom) ≫ (μIso _ _).hom
  rw [CalculusCfg.sum_tensorHom, CalculusCfg.sum_comp, CalculusCfg.comp_sum]

/-- The tensor product keeps multiples in its second argument. -/
theorem tensorHom_smul (c : ℝ≥0∞) (f : R ⟶ S) (g : R' ⟶ S') :
    f ⊗ₘ smul c g = smul c (f ⊗ₘ g) := by
  apply InducedCategory.hom_ext
  show (μIso _ _).inv ≫ (f.hom ⊗ₘ CalculusCfg.smul c g.hom) ≫ (μIso _ _).hom =
    CalculusCfg.smul c ((μIso _ _).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (μIso _ _).hom)
  rw [CalculusCfg.tensorHom_smul, CalculusCfg.smul_comp, CalculusCfg.comp_smul]

/-- The tensor product keeps multiples in its first argument. -/
theorem smul_tensorHom (c : ℝ≥0∞) (f : R ⟶ S) (g : R' ⟶ S') :
    smul c f ⊗ₘ g = smul c (f ⊗ₘ g) := by
  apply InducedCategory.hom_ext
  show (μIso _ _).inv ≫ (CalculusCfg.smul c f.hom ⊗ₘ g.hom) ≫ (μIso _ _).hom =
    CalculusCfg.smul c ((μIso _ _).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (μIso _ _).hom)
  rw [CalculusCfg.smul_tensorHom, CalculusCfg.smul_comp, CalculusCfg.comp_smul]

end Tensor

end InterfaceCfg

/-! ## Where the exponential is injective -/

namespace InterfaceCfg

variable {Sym : Type u}

/-- **The exponential is injective on finite weights** (Paper III at main 556a49f3,
Theorem 8.3 (4), LOG-127): two morphisms of Paper III's `Prog` with the same exponential are
equal when one of them has finite weights, read in `Sym` along a placement. -/
theorem exponential_injective_of_ne_top {R S : InterfaceProg Sym} {f f' : R ⟶ S}
    (i : R.symbols ⊕ S.symbols ↪ Sym) (hf' : ∀ E, InterfaceProg.toSym i f' E ≠ ∞)
    (h : exponential f = exponential f') : f = f' := by
  have hs := (toSym_exponential i f).symm.trans
    ((congrArg (toSym (R := of R) (S := of S) i) h).trans (toSym_exponential i f'))
  exact InducedCategory.hom_ext (CalculusProg.toSym_injective (R := Interface.toProg R)
    (S := Interface.toProg S) i (CfgSeries.exp_injective_of_ne_top hf' hs))

/-- A morphism of Paper III's `Prog` **has one output**, read in `Sym` along a placement `i`:
each of its configurations has exactly one literal on the place of its target, counted as in
`CalculusCfg.OneOutput`. -/
def OneOutput {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym) (f : R ⟶ S) : Prop :=
  ∀ E, InterfaceProg.toSym i f E ≠ 0 →
    (literalsOn (Set.range fun b => i (Sum.inr b)) E.out).length = 1

/-- **The exponential is injective on the morphisms with one output** (Paper III at main
556a49f3, Theorem 8.3 (4), LOG-127). -/
theorem exponential_injective_of_oneOutput {R S : InterfaceProg Sym} {f f' : R ⟶ S}
    (i : R.symbols ⊕ S.symbols ↪ Sym) (hf : OneOutput i f) (hf' : OneOutput i f')
    (h : exponential f = exponential f') : f = f' := by
  have hs := (toSym_exponential i f).symm.trans
    ((congrArg (toSym (R := of R) (S := of S) i) h).trans (toSym_exponential i f'))
  exact InducedCategory.hom_ext (CalculusProg.toSym_injective (R := Interface.toProg R)
    (S := Interface.toProg S) i (CfgSeries.exp_injective_of_literalsOn hf hf' hs))

/-! ### The witness -/

/-- The interface `{a}`: one symbol, with the sign `+`. -/
def positive (a : Sym) : Interface Sym :=
  ⟨{a}, fun _ => .pos⟩

/-- The literal `a⁺ := a⁺(nil)`, for a symbol `nil` of the terms, as in Paper III, Section 2. -/
def plusItem (a nil : Sym) : Item Sym :=
  .literal ⟨.pos, a, .symbol nil⟩

/-- The configuration `[a⁺]`. -/
abbrev plusConfiguration (a nil : Sym) : Configuration Sym :=
  Configuration.mk [plusItem a nil]

/-- `[a⁺] · [a⁺] = [a⁺, a⁺]`: `a⁺` has no variable. -/
theorem plusConfiguration_mul (a nil : Sym) :
    plusConfiguration a nil * plusConfiguration a nil =
      Configuration.mk [plusItem a nil, plusItem a nil] :=
  Configuration.mk_mul_mk_of_apart fun x ⟨e, he, hx⟩ => by
    rw [List.mem_singleton] at he
    subst he
    simp [plusItem, Item.vars, Term.vars] at hx

/-- A series whose configurations are made of copies of `a⁺` lies on `I* ⊗ {a}`. -/
theorem liesOn_plus (a nil : Sym) {σ : Series Sym}
    (hσ : ∀ E, σ E ≠ 0 → ∃ L, E = Configuration.mk L ∧ ∀ x ∈ L, x = plusItem a nil) :
    σ.LiesOn ((InterfaceProg.empty : InterfaceProg Sym).dual.signed ∪ (positive a).signed) := by
  intro E hE p hp
  obtain ⟨L, rfl, hL⟩ := hσ E hE
  rw [Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  rw [hL y hy] at hhead
  simp only [plusItem, Item.head, Option.some.injEq] at hhead
  subst hhead
  exact Or.inr ⟨Finset.mem_singleton_self a, rfl⟩

/-- The point `f := ∞ [a⁺]` of `{a}`, a morphism of Paper III's `Prog`. -/
noncomputable def witness (a nil : Sym) :
    (InterfaceProg.empty : InterfaceProg Sym) ⟶ InterfaceProg.of (positive a) :=
  (InterfaceProg.homEquiv _ _ (Interface.disjoint_empty_left _)).symm
    ⟨Series.single (plusConfiguration a nil) ∞, liesOn_plus a nil fun _ hE =>
      ⟨[plusItem a nil], (Series.single_apply_ne_zero_iff ENNReal.top_ne_zero).1 hE,
        fun _ hx => List.mem_singleton.1 hx⟩⟩

/-- The point `f' := f + [a⁺, a⁺]` of `{a}`. -/
noncomputable def witness' (a nil : Sym) :
    (InterfaceProg.empty : InterfaceProg Sym) ⟶ InterfaceProg.of (positive a) :=
  (InterfaceProg.homEquiv _ _ (Interface.disjoint_empty_left _)).symm
    ⟨Series.single (plusConfiguration a nil) ∞ +
        Series.single (Configuration.mk [plusItem a nil, plusItem a nil]) 1,
      liesOn_plus a nil fun E hE => by
        by_cases h : Series.single (plusConfiguration a nil) ∞ E = 0
        · have hE' : Series.single (Configuration.mk [plusItem a nil, plusItem a nil]) 1 E ≠ 0 :=
            fun h' => hE (by rw [Pi.add_apply, h, h', add_zero])
          refine ⟨[plusItem a nil, plusItem a nil],
            (Series.single_apply_ne_zero_iff one_ne_zero).1 hE', fun x hx => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
          exact hx
        · exact ⟨[plusItem a nil], (Series.single_apply_ne_zero_iff ENNReal.top_ne_zero).1 h,
            fun x hx => List.mem_singleton.1 hx⟩⟩

theorem toSym_witness (a nil : Sym) :
    InterfaceProg.toSym (Interface.place _ _ (Interface.disjoint_empty_left (positive a)))
        (witness a nil) =
      Series.single (plusConfiguration a nil) ∞ :=
  congrArg Subtype.val ((InterfaceProg.homEquiv _ _ _).apply_symm_apply _)

theorem toSym_witness' (a nil : Sym) :
    InterfaceProg.toSym (Interface.place _ _ (Interface.disjoint_empty_left (positive a)))
        (witness' a nil) =
      Series.single (plusConfiguration a nil) ∞ +
        Series.single (Configuration.mk [plusItem a nil, plusItem a nil]) 1 :=
  congrArg Subtype.val ((InterfaceProg.homEquiv _ _ _).apply_symm_apply _)

/-- **The exponential is not faithful** (Paper III at main 556a49f3, Theorem 8.3 (4), LOG-127):
for the points `f := ∞ [a⁺]` and `f' := f + [a⁺, a⁺]` of the interface `{a}` with the sign `+`,
with `a⁺ := a⁺(nil)`, `e^f = e^{f'}`, and `f ≠ f'`. -/
theorem exponential_witness (a nil : Sym) :
    exponential (witness a nil) = exponential (witness' a nil) ∧
      witness a nil ≠ witness' a nil := by
  constructor
  · apply toSym_injective (R := of InterfaceProg.empty) (S := of (positive a))
      (Interface.place _ _ (Interface.disjoint_empty_left (positive a)))
    rw [toSym_exponential, toSym_exponential, toSym_witness, toSym_witness']
    show CfgSeries.exp (CfgSeries.single (plusConfiguration a nil) ∞) =
      CfgSeries.exp (CfgSeries.single (plusConfiguration a nil) ∞ +
        CfgSeries.single (Configuration.mk [plusItem a nil, plusItem a nil]) 1)
    rw [← plusConfiguration_mul, CfgSeries.exp_add, CfgSeries.exp_single_top_mul_exp_single]
  · intro h
    have h2 := congrArg (fun f => InterfaceProg.toSym
      (Interface.place _ _ (Interface.disjoint_empty_left (positive a))) f
        (Configuration.mk [plusItem a nil, plusItem a nil])) h
    simp only [toSym_witness, toSym_witness'] at h2
    have hne : Configuration.mk [plusItem a nil, plusItem a nil] ≠ plusConfiguration a nil := by
      intro h'
      have := congrArg (fun E => (literalsOn Set.univ E.out).length) h'
      simp only [length_literalsOn_out_mk] at this
      simp [plusItem, IsLiteralOn] at this
    have h3 : CfgSeries.single (plusConfiguration a nil) ∞
          (Configuration.mk [plusItem a nil, plusItem a nil]) =
        CfgSeries.single (plusConfiguration a nil) ∞
            (Configuration.mk [plusItem a nil, plusItem a nil]) +
          CfgSeries.single (Configuration.mk [plusItem a nil, plusItem a nil]) 1
            (Configuration.mk [plusItem a nil, plusItem a nil]) := h2
    rw [CfgSeries.single_apply_of_ne hne, CfgSeries.single_apply_self, zero_add] at h3
    exact zero_ne_one h3

end InterfaceCfg

end Contraction.AtOne
