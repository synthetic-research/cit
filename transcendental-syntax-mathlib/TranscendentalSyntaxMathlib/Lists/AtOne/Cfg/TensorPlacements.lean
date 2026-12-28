import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Placements

/-!
# Placements of tensor products, and wires that move them

Paper III (Logic) at main c21fa109, Section 8 (Definition 8.1, LOG-125, and Theorem 8.3, LOG-127). A
morphism of `Cfg` is read in `Sym` along a placement of the symbols of its domain and codomain
(`InterfaceCfg.toSym`). This module changes placements, places tensor products and reads the
structure maps of the symmetric monoidal structure, for the proofs of `Cfg/Bimonoids.lean`.

* **Changing the placement** (`CalculusCfg.toSym_eq_relabel`, `InterfaceCfg.toSym_eq_relabel`,
  `InterfaceCfg.toSym_congr`): read along a placement that factors through another one by a map of
  the symbols, a morphism is its reading along the other placement, relabelled by the map.
* **Wires that move placements** (`InterfaceCfg.WiresAt`): the wires of a relabelling of the
  interfaces that sends each symbol placed by the first placement to the place that the second gives
  it. Composing with such wires, first or last, changes only the placement of the reading
  (`InterfaceCfg.toSym_wiresAt_comp`, `InterfaceCfg.toSym_comp_of_wiresAt`). They contain the
  identities and are closed under composition, inverses and tensor products
  (`InterfaceCfg.wiresAt_id`, `InterfaceCfg.WiresAt.comp`, `InterfaceCfg.WiresAt.inv`,
  `InterfaceCfg.WiresAt.tensorHom`, `InterfaceCfg.WiresAt.whiskerLeft`,
  `InterfaceCfg.WiresAt.whiskerRight`), and the associator, the unitors, the braiding and the middle
  swap `tensorμ` are such wires (`InterfaceCfg.wiresAt_associator_hom`,
  `InterfaceCfg.wiresAt_leftUnitor_hom`, `InterfaceCfg.wiresAt_rightUnitor_hom`,
  `InterfaceCfg.wiresAt_braiding_hom`, `InterfaceCfg.wiresAt_tensorμ`).
* **Tensor placements** (`InterfaceCfg.tensorPlacement`): placements of `R` and of `S` with disjoint
  images place `R ⊗ S`; read along such placements, the tensor product of two morphisms is the
  product of their readings (`InterfaceCfg.toSym_tensorHom_at`). The unit has the empty placement
  (`InterfaceCfg.unitPlacement`), and the signs of `R ⊗ S` and sums over its symbols are those of
  `R` and of `S` (`InterfaceCfg.sign_tensor`, `InterfaceCfg.sum_tensor_symbols`).
* **Copies and disjointness**: the copies `E (k, ·)` of a placement `E` of `ι × α`
  (`InterfaceCfg.placementCopy`), pairwise apart (`InterfaceCfg.placementCopy_ne`); the tactic
  `disjoint_placements`, which proves two placements built from copies, tensor placements and the
  empty placement apart; and relabelling along the extension of a placement
  (`InterfaceCfg.extend_apply_placement`, `InterfaceCfg.extend_apply_of_ne`,
  `InterfaceCfg.extend_apply_of_forall_ne`).

Package declarations used: the field `Logic.Prog.Hom.series`, `Logic.Prog.Relabelling`,
`Logic.Prog.Relabelling.refl`, `Logic.Prog.Relabelling.symm`, the field
`Logic.Prog.Relabelling.toEquiv`, `Logic.Prog.Relabelling.trans`, `Logic.Prog.id_eq_wires`, the
field `Logic.Prog.ports`, `Logic.Prog.wires` (from `ExecutionRules/Category.lean`);
`Logic.Prog.Relabelling.leftUnit`, `Logic.Prog.Relabelling.rightUnit`,
`Logic.Prog.Relabelling.sumCongr`, `Logic.Prog.Relabelling.swap`, `Logic.Prog.associator_hom_def`,
`Logic.Prog.leftUnitor_hom_def`, `Logic.Prog.rightUnitor_hom_def`, `Logic.Prog.tensorHom_def'`,
`Logic.Prog.tensorHom_id_wires`, `Logic.Prog.tensorHom_wires`, `Logic.Prog.tensorHom_wires_id`,
`Logic.Prog.wiresIso_hom`, `Logic.Prog.wiresIso_inv`, `Logic.Prog.wires_comp_wires`,
`Logic.Prog.wires_congr` (from `ExecutionRules/Monoidal.lean`); `Logic.sumElimEmbedding` (from
`ExecutionRules/Rules.lean`); `CalculusCfg` (from `Lists/AtOne/Cfg/Category.lean`);
`CalculusCfg.toSym`, `CalculusCfg.toSym_comp_wires`, `CalculusCfg.toSym_congr`,
`CalculusCfg.toSym_wires_comp`, `Interface.emptyRelabellingCfg`, `Interface.tensorRelabellingCfg`,
`Interface.toCfg`, `InterfaceCfg`, `InterfaceCfg.inducingData`, `InterfaceCfg.toCalculus`,
`InterfaceCfg.toSym`, `InterfaceCfg.toSym_tensorHom`, `InterfaceCfg.εIso`, `InterfaceCfg.μIso` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `SortedCfgSeries.unsort_mapHeads` (from
`Lists/AtOne/Cfg/Placements.lean`); `CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`);
`SortedCfgSeries.mapHeads`, `SortedCfgSeries.mapHeads_comp` (from `Lists/AtOne/Cfg/Rules.lean`); the
field `Interface.sign`, the field `Interface.symbols`, `Interface.tensor`,
`Interface.tensorRelabelling` (from `Lists/AtOne/Prog/Interfaces.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/
namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Contraction.Logic
open Function (Embedding)

universe u

namespace CalculusCfg

variable {Sym : Type u}

/-- Read along a placement that factors through another one by a map of the symbols, a morphism
is its reading along the other placement, relabelled by the map. -/
theorem toSym_eq_relabel {R S : CalculusCfg Sym} {i i₀ : R.ports ⊕ S.ports ↪ Sym}
    (ρ : Sym → Sym) (h : ∀ x, i x = ρ (i₀ x)) (f : R ⟶ S) :
    toSym i f = CfgSeries.relabel ρ (toSym i₀ f) := by
  have hi : (i : R.ports ⊕ S.ports → Sym) = ρ ∘ i₀ := funext h
  unfold toSym
  rw [← SortedCfgSeries.unsort_mapHeads]
  congr 1
  show SortedCfgSeries.mapHeads i f.series =
    SortedCfgSeries.mapHeads ρ (SortedCfgSeries.mapHeads i₀ f.series)
  rw [← SortedCfgSeries.mapHeads_comp, hi]

end CalculusCfg

namespace InterfaceCfg

variable {Sym : Type u}

/-- Read along a placement that factors through another one by a map of the symbols, a morphism
is its reading along the other placement, relabelled by the map. -/
theorem toSym_eq_relabel {R S : InterfaceCfg Sym} {i i₀ : R.symbols ⊕ S.symbols ↪ Sym}
    (ρ : Sym → Sym) (h : ∀ x, i x = ρ (i₀ x)) (f : R ⟶ S) :
    toSym i f = CfgSeries.relabel ρ (toSym i₀ f) :=
  CalculusCfg.toSym_eq_relabel (R := Interface.toCfg R) (S := Interface.toCfg S) ρ h f.hom

/-- A morphism read along two placements that agree. -/
theorem toSym_congr {R S : InterfaceCfg Sym} {i j : R.symbols ⊕ S.symbols ↪ Sym}
    (h : ∀ x, i x = j x) (f : R ⟶ S) : toSym i f = toSym j f :=
  CalculusCfg.toSym_congr (R := Interface.toCfg R) (S := Interface.toCfg S) h f.hom

/-! ### Wires that move placements -/

/-- **`g` is made of wires that move the placement `iA` to `iB`**: `g` is the wires of a
relabelling `e` of the interfaces, with `iB (e x) = iA x` for each symbol `x`. Composing with
such a morphism changes only the placement of the reading (`toSym_comp_of_wiresAt`,
`toSym_wiresAt_comp`). -/
def WiresAt {A B : InterfaceCfg Sym} (g : A ⟶ B) (iA : A.symbols ↪ Sym)
    (iB : B.symbols ↪ Sym) : Prop :=
  ∃ e : Prog.Relabelling (Interface.toCfg A) (Interface.toCfg B),
    g.hom = Prog.wires e ∧ ∀ x, iB (e.toEquiv x) = iA x

/-- **Composing with wires last moves the placement of the codomain back.** -/
theorem toSym_comp_of_wiresAt {P A B : InterfaceCfg Sym} (j : P.symbols ↪ Sym)
    {iA : A.symbols ↪ Sym} {iB : B.symbols ↪ Sym} {g : A ⟶ B} (hg : WiresAt g iA iB)
    (hA : ∀ a b, j a ≠ iA b) (hB : ∀ a b, j a ≠ iB b) (f : P ⟶ A) :
    toSym (sumElimEmbedding j iB hB) (f ≫ g) = toSym (sumElimEmbedding j iA hA) f := by
  obtain ⟨e, he, hpt⟩ := hg
  unfold toSym
  refine (congrArg (CalculusCfg.toSym _) (congrArg (f.hom ≫ ·) he)).trans ?_
  refine (CalculusCfg.toSym_comp_wires _ _ _).trans ?_
  refine CalculusCfg.toSym_congr (fun x => ?_) _
  rcases x with p | x
  · rfl
  · exact hpt x

/-- **Composing with wires first moves the placement of the domain forward.** -/
theorem toSym_wiresAt_comp {A B Q : InterfaceCfg Sym} {iA : A.symbols ↪ Sym}
    {iB : B.symbols ↪ Sym} (k : Q.symbols ↪ Sym) {g : A ⟶ B} (hg : WiresAt g iA iB)
    (hA : ∀ a b, iA a ≠ k b) (hB : ∀ a b, iB a ≠ k b) (f : B ⟶ Q) :
    toSym (sumElimEmbedding iA k hA) (g ≫ f) = toSym (sumElimEmbedding iB k hB) f := by
  obtain ⟨e, he, hpt⟩ := hg
  unfold toSym
  refine (congrArg (CalculusCfg.toSym _) (congrArg (· ≫ f.hom) he)).trans ?_
  refine (CalculusCfg.toSym_wires_comp _ _ _).trans ?_
  refine CalculusCfg.toSym_congr (fun x => ?_) _
  rcases x with y | q
  · show iA (e.toEquiv.symm y) = iB y
    rw [← hpt, Equiv.apply_symm_apply]
  · rfl

/-- The identity is made of wires that keep every placement. -/
theorem wiresAt_id {A : InterfaceCfg Sym} (iA : A.symbols ↪ Sym) : WiresAt (𝟙 A) iA iA :=
  ⟨Prog.Relabelling.refl _, Prog.id_eq_wires _, fun _ => rfl⟩

/-- Two morphisms made of wires, composed, move the placements along both. -/
theorem WiresAt.comp {A B C : InterfaceCfg Sym} {iA : A.symbols ↪ Sym} {iB : B.symbols ↪ Sym}
    {iC : C.symbols ↪ Sym} {g : A ⟶ B} {g' : B ⟶ C} (hg : WiresAt g iA iB)
    (hg' : WiresAt g' iB iC) : WiresAt (g ≫ g') iA iC := by
  obtain ⟨e, he, hpt⟩ := hg
  obtain ⟨e', he', hpt'⟩ := hg'
  refine ⟨e.trans e', ?_, fun x => (hpt' _).trans (hpt x)⟩
  show g.hom ≫ g'.hom = _
  rw [he, he', Prog.wires_comp_wires]

/-- The inverse of an isomorphism made of wires moves the placements back. -/
theorem WiresAt.inv {A B : InterfaceCfg Sym} {iA : A.symbols ↪ Sym} {iB : B.symbols ↪ Sym}
    {g : A ≅ B} (hg : WiresAt g.hom iA iB) : WiresAt g.inv iB iA := by
  obtain ⟨e, he, hpt⟩ := hg
  refine ⟨e.symm, ?_, fun y => ?_⟩
  · have h1 : (Prog.wires e.symm : _ ⟶ _) ≫ Prog.wires e = 𝟙 (Interface.toCfg B) := by
      rw [Prog.wires_comp_wires, Prog.id_eq_wires]
      exact Prog.wires_congr fun y => e.toEquiv.apply_symm_apply y
    have h2 : g.hom.hom ≫ g.inv.hom = 𝟙 (Interface.toCfg A) :=
      congrArg InducedCategory.Hom.hom g.hom_inv_id
    calc g.inv.hom = (Prog.wires e.symm ≫ Prog.wires e) ≫ g.inv.hom := by
          rw [h1, Category.id_comp]
      _ = Prog.wires e.symm := by rw [Category.assoc, ← he, h2, Category.comp_id]
  · show iA (e.toEquiv.symm y) = iB y
    rw [← hpt, Equiv.apply_symm_apply]

/-- Relabelling along the extension of a placement `i` by `u` sends `i a` to `u a`. -/
theorem extend_apply_placement {α : Type*} (i : α ↪ Sym) (u : α → Sym) (ρ : Sym → Sym)
    (a : α) : Function.extend i u ρ (i a) = u a :=
  i.injective.extend_apply u ρ a

/-- The extension of a placement `i` fixes, up to `ρ`, the symbols of a placement apart from
`i`. -/
theorem extend_apply_of_ne {α β : Type*} (i : α ↪ Sym) (u : α → Sym) (ρ : Sym → Sym)
    (j : β ↪ Sym) (h : ∀ a b, i a ≠ j b) (b : β) : Function.extend i u ρ (j b) = ρ (j b) :=
  Function.extend_apply' u ρ (j b) fun ⟨a, ha⟩ => h a b ha

/-- The `k`-th copy `E (k, ·)` of `α`, for a placement `E` of `ι × α`. -/
def placementCopy {ι α : Type*} (E : ι × α ↪ Sym) (k : ι) : α ↪ Sym :=
  (Embedding.sectR k α).trans E

/-- Two copies of `α` with different indices are apart. -/
theorem placementCopy_ne {ι α : Type*} (E : ι × α ↪ Sym) {k k' : ι} (h : k ≠ k') (a b : α) :
    placementCopy E k a ≠ placementCopy E k' b := fun he =>
  h (congrArg Prod.fst (E.injective he))

/-- Disjointness of two placements, read the other way round. -/
theorem ne_symm_placements {α β : Type*} {i : α ↪ Sym} {j : β ↪ Sym} (h : ∀ a b, i a ≠ j b) :
    ∀ b a, j b ≠ i a := fun b a e => h a b e.symm

/-- The extension of a placement `i` fixes, up to `ρ`, a symbol outside the image of `i`. -/
theorem extend_apply_of_forall_ne {α : Type*} (i : α ↪ Sym) (u : α → Sym) (ρ : Sym → Sym)
    {z : Sym} (h : ∀ a, i a ≠ z) : Function.extend i u ρ z = ρ z :=
  Function.extend_apply' u ρ z fun ⟨a, ha⟩ => h a ha

section Tensor

variable [Infinite Sym]

/-- The symbols of `R ⊗ S` are those of `R` and those of `S`: the bijection of
`Interface.tensorRelabelling`. -/
noncomputable def tensorSymbolsEquiv (R S : InterfaceCfg Sym) :
    (R ⊗ S).symbols ≃ R.symbols ⊕ S.symbols :=
  (Interface.tensorRelabelling R S).toEquiv

/-- The placement of `R ⊗ S` given by placements of `R` and of `S` with disjoint images. -/
noncomputable def tensorPlacement {R S : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (h : ∀ a b, iR a ≠ iS b) : (R ⊗ S).symbols ↪ Sym :=
  (tensorSymbolsEquiv R S).toEmbedding.trans (sumElimEmbedding iR iS h)

/-- The placement of `R ⊗ S` sends a symbol to the place of the symbol of `R` or of `S` it
comes from. -/
theorem tensorPlacement_apply {R S : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (h : ∀ a b, iR a ≠ iS b) (x : (R ⊗ S).symbols) :
    tensorPlacement iR iS h x = Sum.elim iR iS (tensorSymbolsEquiv R S x) :=
  rfl

/-- The placement of `R ⊗ S` places the copy of a symbol of `R` as `iR` does. -/
theorem tensorPlacement_symm_inl {R S : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (h : ∀ a b, iR a ≠ iS b) (a : R.symbols) :
    tensorPlacement iR iS h ((tensorSymbolsEquiv R S).symm (Sum.inl a)) = iR a :=
  congrArg (Sum.elim iR iS) ((tensorSymbolsEquiv R S).apply_symm_apply _)

/-- The placement of `R ⊗ S` places the copy of a symbol of `S` as `iS` does. -/
theorem tensorPlacement_symm_inr {R S : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (h : ∀ a b, iR a ≠ iS b) (b : S.symbols) :
    tensorPlacement iR iS h ((tensorSymbolsEquiv R S).symm (Sum.inr b)) = iS b :=
  congrArg (Sum.elim iR iS) ((tensorSymbolsEquiv R S).apply_symm_apply _)

/-- The places of `R ⊗ S` are those of `R` and those of `S`. -/
theorem range_tensorPlacement {R S : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (h : ∀ a b, iR a ≠ iS b) :
    Set.range (tensorPlacement iR iS h) = Set.range iR ∪ Set.range iS := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [tensorPlacement_apply]
    rcases tensorSymbolsEquiv R S x with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨_, tensorPlacement_symm_inl iR iS h a⟩
    · exact ⟨_, tensorPlacement_symm_inr iR iS h b⟩

/-- **The tensor of morphisms is their product, along tensor placements.** -/
theorem toSym_tensorHom_at {R S R' S' : InterfaceCfg Sym}
    {iR : R.symbols ↪ Sym} {iS : S.symbols ↪ Sym} {iR' : R'.symbols ↪ Sym}
    {iS' : S'.symbols ↪ Sym} (hRS : ∀ a b, iR a ≠ iS b) (hRS' : ∀ a b, iR' a ≠ iS' b)
    (h : ∀ a b, tensorPlacement iR iS hRS a ≠ tensorPlacement iR' iS' hRS' b)
    (hRR' : ∀ a b, iR a ≠ iR' b) (hSS' : ∀ a b, iS a ≠ iS' b) (f : R ⟶ R') (g : S ⟶ S') :
    toSym (sumElimEmbedding (tensorPlacement iR iS hRS) (tensorPlacement iR' iS' hRS') h)
        (f ⊗ₘ g) =
      toSym (sumElimEmbedding iR iR' hRR') f * toSym (sumElimEmbedding iS iS' hSS') g := by
  rw [toSym_tensorHom]
  congr 1
  · refine toSym_congr (fun x => ?_) f
    rcases x with a | a
    · exact tensorPlacement_symm_inl iR iS hRS a
    · exact tensorPlacement_symm_inl iR' iS' hRS' a
  · refine toSym_congr (fun x => ?_) g
    rcases x with b | b
    · exact tensorPlacement_symm_inr iR iS hRS b
    · exact tensorPlacement_symm_inr iR' iS' hRS' b

/-- The placement of the unit, which has no symbol. -/
def unitPlacement : (𝟙_ (InterfaceCfg Sym)).symbols ↪ Sym :=
  ⟨fun x => absurd x.2 (Finset.notMem_empty _), fun x => absurd x.2 (Finset.notMem_empty _)⟩

/-- **Tensors of wires are wires**: they move the placements of the tensor products. -/
theorem WiresAt.tensorHom {A B C D : InterfaceCfg Sym} {iA : A.symbols ↪ Sym}
    {iB : B.symbols ↪ Sym} {iC : C.symbols ↪ Sym} {iD : D.symbols ↪ Sym} {g : A ⟶ B}
    {g' : C ⟶ D} (hg : WiresAt g iA iB) (hg' : WiresAt g' iC iD) (hAC : ∀ a b, iA a ≠ iC b)
    (hBD : ∀ a b, iB a ≠ iD b) :
    WiresAt (g ⊗ₘ g') (tensorPlacement iA iC hAC) (tensorPlacement iB iD hBD) := by
  obtain ⟨e, he, hpt⟩ := hg
  obtain ⟨e', he', hpt'⟩ := hg'
  refine ⟨(Interface.tensorRelabellingCfg A C).symm.symm.trans
    ((e.sumCongr e').trans (Interface.tensorRelabellingCfg B D).symm), ?_, fun x => ?_⟩
  · show Prog.wires (Interface.tensorRelabellingCfg A C).symm.symm ≫
        (g.hom ⊗ₘ g'.hom) ≫ Prog.wires (Interface.tensorRelabellingCfg B D).symm = _
    rw [he, he', Prog.tensorHom_def', Prog.tensorHom_wires, Prog.wires_comp_wires,
      Prog.wires_comp_wires]
  · show Sum.elim iB iD ((Interface.tensorRelabelling B D).toEquiv
        ((Interface.tensorRelabelling B D).toEquiv.symm
          (Sum.map e.toEquiv e'.toEquiv ((Interface.tensorRelabelling A C).toEquiv x)))) =
      Sum.elim iA iC ((Interface.tensorRelabelling A C).toEquiv x)
    rw [Equiv.apply_symm_apply]
    rcases (Interface.tensorRelabelling A C).toEquiv x with a | c
    · exact hpt a
    · exact hpt' c

/-- Wires tensored on the left with an identity move the placement of the right factor. -/
theorem WiresAt.whiskerLeft {A B C : InterfaceCfg Sym} (iC : C.symbols ↪ Sym)
    {iA : A.symbols ↪ Sym} {iB : B.symbols ↪ Sym} {g : A ⟶ B} (hg : WiresAt g iA iB)
    (hCA : ∀ a b, iC a ≠ iA b) (hCB : ∀ a b, iC a ≠ iB b) :
    WiresAt (C ◁ g) (tensorPlacement iC iA hCA) (tensorPlacement iC iB hCB) := by
  rw [← id_tensorHom]
  exact (wiresAt_id iC).tensorHom hg hCA hCB

/-- Wires tensored on the right with an identity move the placement of the left factor. -/
theorem WiresAt.whiskerRight {A B C : InterfaceCfg Sym} {iA : A.symbols ↪ Sym}
    {iB : B.symbols ↪ Sym} {g : A ⟶ B} (hg : WiresAt g iA iB) (iC : C.symbols ↪ Sym)
    (hAC : ∀ a b, iA a ≠ iC b) (hBC : ∀ a b, iB a ≠ iC b) :
    WiresAt (g ▷ C) (tensorPlacement iA iC hAC) (tensorPlacement iB iC hBC) := by
  rw [← tensorHom_id]
  exact hg.tensorHom (wiresAt_id iC) hAC hBC

/-- **The associator is wires**: it moves the placement of `(R ⊗ S) ⊗ T` built from `iR`,
`iS` and `iT` to that of `R ⊗ (S ⊗ T)`. -/
theorem wiresAt_associator_hom {R S T : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (iT : T.symbols ↪ Sym) (hRS : ∀ a b, iR a ≠ iS b)
    (hRS_T : ∀ a b, tensorPlacement iR iS hRS a ≠ iT b) (hST : ∀ a b, iS a ≠ iT b)
    (hR_ST : ∀ a b, iR a ≠ tensorPlacement iS iT hST b) :
    WiresAt (α_ R S T).hom (tensorPlacement (tensorPlacement iR iS hRS) iT hRS_T)
      (tensorPlacement iR (tensorPlacement iS iT hST) hR_ST) := by
  have hC := (inducingData (Sym := Sym)).associator_eq R S T
  simp only [inducedFunctor_map, inducingData, Iso.trans_hom,
    Iso.symm_hom, tensorIso_hom, Iso.refl_hom, μIso, Prog.wiresIso_hom,
    Prog.wiresIso_inv, Prog.tensorHom_def', Prog.associator_hom_def, Prog.tensorHom_wires_id,
    Prog.tensorHom_id_wires, Prog.wires_comp_wires] at hC
  refine ⟨_, hC, fun x => ?_⟩
  show Sum.elim iR (tensorPlacement iS iT hST)
      ((Interface.tensorRelabelling R (Interface.tensor S T)).toEquiv
      ((Interface.tensorRelabelling R (Interface.tensor S T)).toEquiv.symm
        (Sum.map id (Interface.tensorRelabelling S T).toEquiv.symm
          (Equiv.sumAssoc _ _ _ (Sum.map (Interface.tensorRelabelling R S).toEquiv id
            ((Interface.tensorRelabelling (Interface.tensor R S) T).toEquiv x)))))) =
    Sum.elim (tensorPlacement iR iS hRS) iT
      ((Interface.tensorRelabelling (Interface.tensor R S) T).toEquiv x)
  rw [Equiv.apply_symm_apply]
  rcases (Interface.tensorRelabelling (Interface.tensor R S) T).toEquiv x with z | c
  · show Sum.elim iR (tensorPlacement iS iT hST)
        (Sum.map id (Interface.tensorRelabelling S T).toEquiv.symm
          (Equiv.sumAssoc _ _ _ (Sum.inl ((Interface.tensorRelabelling R S).toEquiv z)))) =
      Sum.elim iR iS ((Interface.tensorRelabelling R S).toEquiv z)
    rcases (Interface.tensorRelabelling R S).toEquiv z with a | b
    · rfl
    · exact tensorPlacement_symm_inl iS iT hST b
  · exact tensorPlacement_symm_inr iS iT hST c

/-- **The left unitor is wires**: it moves the placement of `I ⊗ R` built from `iR` to `iR`. -/
theorem wiresAt_leftUnitor_hom {R : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (h : ∀ a b, unitPlacement a ≠ iR b) :
    WiresAt (λ_ R).hom (tensorPlacement unitPlacement iR h) iR := by
  have hC := (inducingData (Sym := Sym)).leftUnitor_eq R
  simp only [inducedFunctor_map, inducingData, Iso.trans_hom,
    Iso.symm_hom, tensorIso_hom, Iso.refl_hom, μIso, εIso,
    Prog.wiresIso_inv, Prog.tensorHom_def', Prog.leftUnitor_hom_def,
    Prog.tensorHom_wires_id, Prog.wires_comp_wires] at hC
  refine ⟨_, hC, fun x => ?_⟩
  show iR ((Prog.Relabelling.leftUnit (toCalculus.obj R)).toEquiv
      (Sum.map Interface.emptyRelabellingCfg.symm.toEquiv id
        ((Interface.tensorRelabelling (𝟙_ (InterfaceCfg Sym)) R).toEquiv x))) =
    Sum.elim unitPlacement iR ((Interface.tensorRelabelling (𝟙_ (InterfaceCfg Sym)) R).toEquiv x)
  rcases (Interface.tensorRelabelling (𝟙_ (InterfaceCfg Sym)) R).toEquiv x with z | a
  · exact absurd z.2 (Finset.notMem_empty _)
  · rfl

/-- **The right unitor is wires**: it moves the placement of `R ⊗ I` built from `iR` to `iR`.
-/
theorem wiresAt_rightUnitor_hom {R : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (h : ∀ a b, iR a ≠ unitPlacement b) :
    WiresAt (ρ_ R).hom (tensorPlacement iR unitPlacement h) iR := by
  have hC := (inducingData (Sym := Sym)).rightUnitor_eq R
  simp only [inducedFunctor_map, inducingData, Iso.trans_hom,
    Iso.symm_hom, tensorIso_hom, Iso.refl_hom, μIso, εIso,
    Prog.wiresIso_inv, Prog.tensorHom_def', Prog.rightUnitor_hom_def,
    Prog.tensorHom_id_wires, Prog.wires_comp_wires] at hC
  refine ⟨_, hC, fun x => ?_⟩
  show iR ((Prog.Relabelling.rightUnit (toCalculus.obj R)).toEquiv
      (Sum.map id Interface.emptyRelabellingCfg.symm.toEquiv
        ((Interface.tensorRelabelling R (𝟙_ (InterfaceCfg Sym))).toEquiv x))) =
    Sum.elim iR unitPlacement ((Interface.tensorRelabelling R (𝟙_ (InterfaceCfg Sym))).toEquiv x)
  rcases (Interface.tensorRelabelling R (𝟙_ (InterfaceCfg Sym))).toEquiv x with a | z
  · rfl
  · exact absurd z.2 (Finset.notMem_empty _)

/-- **The braiding is wires**: it moves the placement of `R ⊗ S` built from `iR` and `iS` to
that of `S ⊗ R`. -/
theorem wiresAt_braiding_hom {R S : InterfaceCfg Sym} (iR : R.symbols ↪ Sym)
    (iS : S.symbols ↪ Sym) (hRS : ∀ a b, iR a ≠ iS b) (hSR : ∀ a b, iS a ≠ iR b) :
    WiresAt (β_ R S).hom (tensorPlacement iR iS hRS) (tensorPlacement iS iR hSR) := by
  have hC : (β_ R S).hom.hom =
      Prog.wires (Interface.tensorRelabellingCfg R S).symm.symm ≫
        (Prog.wires (Prog.Relabelling.swap (Interface.toCfg R) (Interface.toCfg S)) ≫
          Prog.wires (Interface.tensorRelabellingCfg S R).symm) :=
    toCalculus.map_preimage _
  rw [Prog.wires_comp_wires, Prog.wires_comp_wires] at hC
  refine ⟨_, hC, fun x => ?_⟩
  show Sum.elim iS iR ((Interface.tensorRelabelling S R).toEquiv
      ((Interface.tensorRelabelling S R).toEquiv.symm
        (Equiv.sumComm _ _ ((Interface.tensorRelabelling R S).toEquiv x)))) =
    Sum.elim iR iS ((Interface.tensorRelabelling R S).toEquiv x)
  rw [Equiv.apply_symm_apply]
  rcases (Interface.tensorRelabelling R S).toEquiv x with a | b <;> rfl

/-- A placement of `R ⊗ S` is apart from a placement `j` apart from those of `R` and `S`. -/
theorem tensorPlacement_ne {R S P : InterfaceCfg Sym} {iR : R.symbols ↪ Sym}
    {iS : S.symbols ↪ Sym} {h : ∀ a b, iR a ≠ iS b} {j : P.symbols ↪ Sym}
    (hR : ∀ a b, iR a ≠ j b) (hS : ∀ a b, iS a ≠ j b) :
    ∀ x b, tensorPlacement iR iS h x ≠ j b := by
  intro x b
  rw [tensorPlacement_apply]
  generalize (tensorSymbolsEquiv R S) x = y
  rcases y with a | a
  · exact hR a b
  · exact hS a b

/-- A placement `j` apart from those of `R` and `S` is apart from that of `R ⊗ S`. -/
theorem ne_tensorPlacement {R S P : InterfaceCfg Sym} {iR : R.symbols ↪ Sym}
    {iS : S.symbols ↪ Sym} {h : ∀ a b, iR a ≠ iS b} {j : P.symbols ↪ Sym}
    (hR : ∀ a b, j a ≠ iR b) (hS : ∀ a b, j a ≠ iS b) :
    ∀ a x, j a ≠ tensorPlacement iR iS h x := fun a x =>
  (tensorPlacement_ne (fun b c => (hR c b).symm) (fun b c => (hS c b).symm) x a).symm

/-- The placement of the unit, which has no symbols, is apart from every placement. -/
theorem unitPlacement_ne {P : InterfaceCfg Sym} (j : P.symbols ↪ Sym) :
    ∀ x b, (unitPlacement : (𝟙_ (InterfaceCfg Sym)).symbols ↪ Sym) x ≠ j b := fun x =>
  absurd x.2 (Finset.notMem_empty _)

/-- Every placement is apart from that of the unit, which has no symbols. -/
theorem ne_unitPlacement {P : InterfaceCfg Sym} (j : P.symbols ↪ Sym) :
    ∀ a x, j a ≠ (unitPlacement : (𝟙_ (InterfaceCfg Sym)).symbols ↪ Sym) x := fun _ x =>
  absurd x.2 (Finset.notMem_empty _)

/-- Proves that two placements built from copies `(Embedding.sectR k _).trans E`,
`tensorPlacement` and `unitPlacement` have no common image; fails when a goal stays open. -/
scoped macro "disjoint_placements" : tactic => `(tactic| focus
  ((repeat' first
    | exact unitPlacement_ne _
    | exact ne_unitPlacement _
    | apply tensorPlacement_ne
    | apply ne_tensorPlacement
    | exact placementCopy_ne _ (by decide)
    | assumption
    | exact ne_symm_placements (by assumption)); done))

/-- The sign of a symbol of `R ⊗ S` is that of the symbol of `R` or of `S` it comes from. -/
theorem sign_tensor (R S : InterfaceCfg Sym) (x : (R ⊗ S).symbols) :
    (R ⊗ S).sign x = Sum.elim R.sign S.sign ((tensorSymbolsEquiv R S) x) :=
  rfl

/-- The copy in `R ⊗ S` of a symbol of `R` has its sign. -/
theorem sign_tensor_symm_inl (R S : InterfaceCfg Sym) (a : R.symbols) :
    (R ⊗ S).sign ((tensorSymbolsEquiv R S).symm (Sum.inl a)) = R.sign a :=
  congrArg (Sum.elim R.sign S.sign) ((tensorSymbolsEquiv R S).apply_symm_apply _)

/-- The copy in `R ⊗ S` of a symbol of `S` has its sign. -/
theorem sign_tensor_symm_inr (R S : InterfaceCfg Sym) (b : S.symbols) :
    (R ⊗ S).sign ((tensorSymbolsEquiv R S).symm (Sum.inr b)) = S.sign b :=
  congrArg (Sum.elim R.sign S.sign) ((tensorSymbolsEquiv R S).apply_symm_apply _)

/-- A sum over the symbols of `R ⊗ S` is the sum over those of `R` and over those of `S`. -/
theorem sum_tensor_symbols {M : Type*} [AddCommMonoid M] (R S : InterfaceCfg Sym)
    (f : (R ⊗ S).symbols → M) :
    ∑ x, f x = ∑ a, f ((tensorSymbolsEquiv R S).symm (Sum.inl a)) +
      ∑ b, f ((tensorSymbolsEquiv R S).symm (Sum.inr b)) := by
  rw [← Fintype.sum_sum_type (fun y => f ((tensorSymbolsEquiv R S).symm y))]
  exact Fintype.sum_equiv (tensorSymbolsEquiv R S) _ _ fun x => by
    rw [Equiv.symm_apply_apply]

/-- **The middle swap moves the placements**: `tensorμ` is wires from `(p₁ ⊗ p₂) ⊗ (q₁ ⊗ q₂)`
to `(p₁ ⊗ q₁) ⊗ (p₂ ⊗ q₂)`. -/
theorem wiresAt_tensorμ {X₁ X₂ Y₁ Y₂ : InterfaceCfg Sym} (p₁ : X₁.symbols ↪ Sym)
    (p₂ : X₂.symbols ↪ Sym) (q₁ : Y₁.symbols ↪ Sym) (q₂ : Y₂.symbols ↪ Sym)
    (h₁₂ : ∀ a b, p₁ a ≠ p₂ b) (h₁₃ : ∀ a b, p₁ a ≠ q₁ b) (h₁₄ : ∀ a b, p₁ a ≠ q₂ b)
    (h₂₃ : ∀ a b, p₂ a ≠ q₁ b) (h₂₄ : ∀ a b, p₂ a ≠ q₂ b) (h₃₄ : ∀ a b, q₁ a ≠ q₂ b) :
    WiresAt (tensorμ X₁ X₂ Y₁ Y₂)
      (tensorPlacement (tensorPlacement p₁ p₂ h₁₂) (tensorPlacement q₁ q₂ h₃₄)
        (by disjoint_placements))
      (tensorPlacement (tensorPlacement p₁ q₁ h₁₃) (tensorPlacement p₂ q₂ h₂₄)
        (by disjoint_placements)) := by
  unfold tensorμ
  exact (wiresAt_associator_hom p₁ p₂ (tensorPlacement q₁ q₂ h₃₄) h₁₂ (by disjoint_placements)
    (by disjoint_placements) (by disjoint_placements)).comp
    ((WiresAt.whiskerLeft p₁ (wiresAt_associator_hom p₂ q₁ q₂ h₂₃ (by disjoint_placements) h₃₄
      (by disjoint_placements)).inv (by disjoint_placements) (by disjoint_placements)).comp
    ((WiresAt.whiskerLeft p₁ (WiresAt.whiskerRight (wiresAt_braiding_hom p₂ q₁ h₂₃
      (by disjoint_placements)) q₂ (by disjoint_placements) (by disjoint_placements))
      (by disjoint_placements) (by disjoint_placements)).comp
    ((WiresAt.whiskerLeft p₁ (wiresAt_associator_hom q₁ p₂ q₂ (by disjoint_placements)
      (by disjoint_placements) h₂₄ (by disjoint_placements)) (by disjoint_placements)
      (by disjoint_placements)).comp
    (wiresAt_associator_hom p₁ q₁ (tensorPlacement p₂ q₂ h₂₄) h₁₃ (by disjoint_placements)
      (by disjoint_placements) (by disjoint_placements)).inv)))

end Tensor

end InterfaceCfg

end Contraction.AtOne
