import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.TensorPlacements
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.WiresAlong
import Mathlib.CategoryTheory.Monoidal.Bimon_

/-!
# The bimonoid of an interface in Cfg

Paper III (Logic) at main c21fa109, Section 8.2, the paragraph before Theorem 8.7 (LOG-132),
`s8-configurations.tex`: for every interface `R`, `(R, [ ], e^{Δ_R})` is a commutative comonoid of
`Cfg`, with `Δ_R := w_R' + w_R''` the sum of the wires of `R` to two copies, and `μ_R^{(2)}` merges
the two copies back to `R`. The paper obtains the comonoid from Lemma 7.7 (LOG-093) and the
exponential; this module proves its laws in `Cfg` directly, by reading the morphisms in one set of
symbols along placements (`Cfg/TensorPlacements.lean`) and executing exponentials of wires
(`Cfg/WireFans.lean`). It also proves that `μ_R := μ_R^{(2)}` and `[ ]` make `R` a commutative
monoid, and that the two structures make `R` a bimonoid, which the route of Theorem 8.7(1) by
convolution uses. Everything holds for every interface, for `Sym` infinite.

* **The structure maps** (`InterfaceCfg.expDiagonal`, `InterfaceCfg.emptyTest`,
  `InterfaceCfg.merge`, `InterfaceCfg.emptyPoint`): `e^{Δ_R}` and `μ_R`, the wires against and along
  the map `InterfaceCfg.fold` of `R ⊗ R` onto `R` that is the identity on each copy, and the counit
  `[ ] = e^{zs}` and the unit `[ ]`, the wires against and along the empty map. Read along
  placements they are exponentials of wires (`InterfaceCfg.toSym_expDiagonal`,
  `InterfaceCfg.toSym_merge`, `InterfaceCfg.toSym_emptyTest`, `InterfaceCfg.toSym_emptyPoint`), and
  composing with `e^{Δ_R}` first or with `μ_R` last relabels (`InterfaceCfg.toSym_expDiagonal_comp`,
  `InterfaceCfg.toSym_comp_merge`).
* **The comonoid** (`InterfaceCfg.comonObj`, `InterfaceCfg.isCommComonObj`): the counit laws
  (`InterfaceCfg.expDiagonal_whiskerRight_emptyTest`,
  `InterfaceCfg.expDiagonal_whiskerLeft_emptyTest`), coassociativity
  (`InterfaceCfg.expDiagonal_whiskerLeft_expDiagonal`) and cocommutativity
  (`InterfaceCfg.expDiagonal_braiding`), each by the bipartite law or by the wires with no partner.
* **The monoid** (`InterfaceCfg.monObj`, `InterfaceCfg.isCommMonObj`): the unit laws
  (`InterfaceCfg.emptyPoint_whiskerRight_merge`, `InterfaceCfg.whiskerLeft_emptyPoint_merge`),
  associativity (`InterfaceCfg.merge_whiskerRight_merge`) and commutativity
  (`InterfaceCfg.braiding_merge`).
* **The bimonoid** (`InterfaceCfg.bimonObj`): the bialgebra law `μ_R ≫ e^{Δ_R} = (e^{Δ_R} ⊗ e^{Δ_R})
  ≫ tensorμ ≫ (μ_R ⊗ μ_R)` (`InterfaceCfg.merge_expDiagonal`, through
  `InterfaceCfg.toSym_tensorHom_expDiagonal_comp`): both sides read as the exponential of the wires
  from each of the two copies of each symbol to each of its two copies, by the bipartite law on many
  symbols; and the laws of the unit and the counit (`InterfaceCfg.emptyPoint_expDiagonal`,
  `InterfaceCfg.merge_emptyTest`, `InterfaceCfg.emptyPoint_emptyTest`).

Not proved here: (F3) of the proof of Theorem 8.7, that the iterated comultiplications of
`(R, [ ], e^{Δ_R})` are the `e^{Δ_R^{(n)}}`; `μ_R^{(n)}` and `e^{Δ_R^{(n)}}` for `n ≥ 3`, which are
not defined as morphisms; and composing with `μ_R^{(n)}` last, proved only for `n = 2`
(`InterfaceCfg.toSym_comp_merge`).

The five structures are instances only in the scope `InterfaceCfg.Bimonoid`
(`open scoped InterfaceCfg.Bimonoid`), and the comonoid and the monoid are local instances in
this module. Mathlib makes the unit a monoid, and a tensor `A ⊗ B` a monoid and a comonoid from
the structures of `A` and `B`; on those objects the structures of this module would apply as
well; the two are not equal by definition, and no equality between them is proved here. The scope
keeps them out of the modules that do not ask for them.

Package declarations used: `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`InterfaceCfg`, `InterfaceCfg.toSym`, `InterfaceCfg.toSym_injective` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `InterfaceCfg.toSym_comp_at` (from
`Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`, `CfgSeries.exp`, `CfgSeries.exp_add`,
`CfgSeries.exp_zero`, `CfgSeries.single` (from `Lists/AtOne/Cfg/Product.lean`); `CfgSeries.relabel`,
`CfgSeries.relabel_mul` (from `Lists/AtOne/Cfg/Relabelling.lean`); `CfgWires.wireConfiguration_flip`
(from `Lists/AtOne/Cfg/Splitting.lean`); `InterfaceCfg.WiresAt.inv`,
`InterfaceCfg.extend_apply_of_forall_ne`, `InterfaceCfg.extend_apply_of_ne`,
`InterfaceCfg.extend_apply_placement`, `InterfaceCfg.placementCopy`,
`InterfaceCfg.placementCopy_ne`, `InterfaceCfg.sign_tensor`, `InterfaceCfg.sign_tensor_symm_inl`,
`InterfaceCfg.sign_tensor_symm_inr`, `InterfaceCfg.sum_tensor_symbols`,
`InterfaceCfg.tensorPlacement`, `InterfaceCfg.tensorPlacement_ne`,
`InterfaceCfg.tensorPlacement_symm_inl`, `InterfaceCfg.tensorPlacement_symm_inr`,
`InterfaceCfg.tensorSymbolsEquiv`, `InterfaceCfg.toSym_comp_of_wiresAt`,
`InterfaceCfg.toSym_tensorHom_at`, `InterfaceCfg.toSym_wiresAt_comp`, `InterfaceCfg.unitPlacement`,
`InterfaceCfg.wiresAt_associator_hom`, `InterfaceCfg.wiresAt_braiding_hom`,
`InterfaceCfg.wiresAt_leftUnitor_hom`, `InterfaceCfg.wiresAt_rightUnitor_hom`,
`InterfaceCfg.wiresAt_tensorμ` (from `Lists/AtOne/Cfg/TensorPlacements.lean`);
`CfgSeries.expect_exp_sum_sum_wire_mul_exp_sum_sum_wire`,
`CfgSeries.expect_exp_sum_wire_of_sources`, `CfgSeries.expect_one`, `CfgSeries.relabel_exp_sum_wire`
(from `Lists/AtOne/Cfg/WireFans.lean`); `CfgWires.wireConfiguration` (from
`Lists/AtOne/Cfg/Wires.lean`); `InterfaceCfg.cowiresAlong`,
`InterfaceCfg.toSym_comp_eq_relabel_of_toSym_eq_exp`, `InterfaceCfg.toSym_comp_of_toSym_eq_exp`,
`InterfaceCfg.toSym_cowiresAlong`, `InterfaceCfg.toSym_id_at`, `InterfaceCfg.toSym_wiresAlong`,
`InterfaceCfg.wiresAlong` (from `Lists/AtOne/Cfg/WiresAlong.lean`);
`Interface.exists_embedding_avoid`, the field `Interface.sign`, the field `Interface.symbols` (from
`Lists/AtOne/Prog/Interfaces.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Contraction.Logic
open Function (Embedding)

universe u

namespace InterfaceCfg

variable {Sym : Type u}

section Tensor

variable [Infinite Sym]

/-- The map `R ⊗ R → R` that is the identity on each copy of `R`. -/
noncomputable def fold (R : InterfaceCfg Sym) (x : (R ⊗ R).symbols) : R.symbols :=
  Sum.elim id id ((tensorSymbolsEquiv R R) x)

/-- `fold` sends the first copy of a symbol to the symbol. -/
theorem fold_symm_inl (R : InterfaceCfg Sym) (a : R.symbols) :
    fold R ((tensorSymbolsEquiv R R).symm (Sum.inl a)) = a :=
  congrArg (Sum.elim id id) ((tensorSymbolsEquiv R R).apply_symm_apply _)

/-- `fold` sends the second copy of a symbol to the symbol. -/
theorem fold_symm_inr (R : InterfaceCfg Sym) (a : R.symbols) :
    fold R ((tensorSymbolsEquiv R R).symm (Sum.inr a)) = a :=
  congrArg (Sum.elim id id) ((tensorSymbolsEquiv R R).apply_symm_apply _)

/-- `fold` keeps the signs. -/
theorem sign_fold (R : InterfaceCfg Sym) (x : (R ⊗ R).symbols) :
    R.sign (fold R x) = (R ⊗ R).sign x := by
  rw [sign_tensor]
  unfold fold
  generalize (tensorSymbolsEquiv R R) x = y
  rcases y with a | a <;> rfl

/-- **The comultiplication of `R`**: the exponential of the wires from each symbol of `R` to its
two copies in `R ⊗ R`, Paper III's `e^{Δ_R}` with `Δ_R := w_R' + w_R''`. -/
noncomputable def expDiagonal (R : InterfaceCfg Sym) : R ⟶ R ⊗ R :=
  cowiresAlong (fold R) (sign_fold R)

/-- **The counit of `R`**: `[ ] = e^{zs}`, the exponential of no wires. -/
noncomputable def emptyTest (R : InterfaceCfg Sym) : R ⟶ 𝟙_ (InterfaceCfg Sym) :=
  cowiresAlong (fun x => absurd x.2 (Finset.notMem_empty _))
    fun x => absurd x.2 (Finset.notMem_empty _)

/-- **The multiplication of `R`**: the exponential of the wires from the two copies of each
symbol in `R ⊗ R` to the symbol. -/
noncomputable def merge (R : InterfaceCfg Sym) : R ⊗ R ⟶ R :=
  wiresAlong (fold R) (sign_fold R)

/-- **The unit of `R`**: `[ ]`, the exponential of no wires. -/
noncomputable def emptyPoint (R : InterfaceCfg Sym) : 𝟙_ (InterfaceCfg Sym) ⟶ R :=
  wiresAlong (fun x => absurd x.2 (Finset.notMem_empty _))
    fun x => absurd x.2 (Finset.notMem_empty _)

/-- The comultiplication, read along placements: the exponential of the wires from each `c a` to
`d₁ a` and to `d₂ a`. -/
theorem toSym_expDiagonal (R : InterfaceCfg Sym) (c d₁ d₂ : R.symbols ↪ Sym)
    (h₁₂ : ∀ a b, d₁ a ≠ d₂ b) (h : ∀ a x, c a ≠ tensorPlacement d₁ d₂ h₁₂ x) :
    toSym (sumElimEmbedding c (tensorPlacement d₁ d₂ h₁₂) h) (expDiagonal R) = CfgSeries.exp
      (∑ a, CfgSeries.single (CfgWires.wireConfiguration (R.sign a) (c a) (d₁ a)) 1 +
        ∑ a, CfgSeries.single (CfgWires.wireConfiguration (R.sign a) (c a) (d₂ a)) 1) := by
  rw [expDiagonal, toSym_cowiresAlong, sum_tensor_symbols]
  simp only [fold_symm_inl, fold_symm_inr, sign_tensor_symm_inl, sign_tensor_symm_inr,
    tensorPlacement_symm_inl, tensorPlacement_symm_inr]

/-- The multiplication, read along placements: the exponential of the wires from each `d₁ a`
and `d₂ a` to `c a`. -/
theorem toSym_merge (R : InterfaceCfg Sym) (c d₁ d₂ : R.symbols ↪ Sym)
    (h₁₂ : ∀ a b, d₁ a ≠ d₂ b) (h : ∀ x a, tensorPlacement d₁ d₂ h₁₂ x ≠ c a) :
    toSym (sumElimEmbedding (tensorPlacement d₁ d₂ h₁₂) c h) (merge R) = CfgSeries.exp
      (∑ a, CfgSeries.single (CfgWires.wireConfiguration (R.sign a) (d₁ a) (c a)) 1 +
        ∑ a, CfgSeries.single (CfgWires.wireConfiguration (R.sign a) (d₂ a) (c a)) 1) := by
  rw [merge, toSym_wiresAlong, sum_tensor_symbols]
  simp only [fold_symm_inl, fold_symm_inr, sign_tensor_symm_inl, sign_tensor_symm_inr,
    tensorPlacement_symm_inl, tensorPlacement_symm_inr]

/-- The counit, read along a placement: `[ ]`. -/
theorem toSym_emptyTest (R : InterfaceCfg Sym) (c : R.symbols ↪ Sym)
    (h : ∀ a x, c a ≠ (unitPlacement : (𝟙_ (InterfaceCfg Sym)).symbols ↪ Sym) x) :
    toSym (sumElimEmbedding c unitPlacement h) (emptyTest R) = 1 := by
  have : IsEmpty (𝟙_ (InterfaceCfg Sym)).symbols :=
    ⟨fun x => absurd x.2 (Finset.notMem_empty _)⟩
  rw [emptyTest, toSym_cowiresAlong, Fintype.sum_empty, CfgSeries.exp_zero]

/-- The unit, read along a placement: `[ ]`. -/
theorem toSym_emptyPoint (R : InterfaceCfg Sym) (c : R.symbols ↪ Sym)
    (h : ∀ x a, (unitPlacement : (𝟙_ (InterfaceCfg Sym)).symbols ↪ Sym) x ≠ c a) :
    toSym (sumElimEmbedding unitPlacement c h) (emptyPoint R) = 1 := by
  have : IsEmpty (𝟙_ (InterfaceCfg Sym)).symbols :=
    ⟨fun x => absurd x.2 (Finset.notMem_empty _)⟩
  rw [emptyPoint, toSym_wiresAlong, Fintype.sum_empty, CfgSeries.exp_zero]

/-- **Composing with the comultiplication first** relabels the two copies `d₁ a` and `d₂ a` to
`c a`. -/
theorem toSym_expDiagonal_comp {R Q : InterfaceCfg Sym} {c d₁ d₂ : R.symbols ↪ Sym}
    {k : Q.symbols ↪ Sym} (h₁₂ : ∀ a b, d₁ a ≠ d₂ b)
    (hc : ∀ a x, c a ≠ tensorPlacement d₁ d₂ h₁₂ x) (hck : ∀ a b, c a ≠ k b)
    (hdk : ∀ x b, tensorPlacement d₁ d₂ h₁₂ x ≠ k b) (g : R ⊗ R ⟶ Q) :
    toSym (sumElimEmbedding c k hck) (expDiagonal R ≫ g) =
      CfgSeries.relabel (Function.extend d₁ c (Function.extend d₂ c id))
        (toSym (sumElimEmbedding (tensorPlacement d₁ d₂ h₁₂) k hdk) g) := by
  refine toSym_comp_of_toSym_eq_exp c (tensorPlacement d₁ d₂ h₁₂) k hc hck hdk (R ⊗ R).sign
    (fun x => c (fold R x)) (tensorPlacement d₁ d₂ h₁₂)
    (toSym_cowiresAlong c _ hc (fold R) (sign_fold R)) (tensorPlacement d₁ d₂ h₁₂).injective rfl
    (fun x => Set.mem_range_self _)
    (fun t b h => congrArg (R ⊗ R).sign ((tensorPlacement d₁ d₂ h₁₂).injective h)) g _
    (fun x => ?_) (fun y hy => ?_)
  · obtain ⟨z, rfl⟩ := (tensorSymbolsEquiv R R).symm.surjective x
    rcases z with a | a
    · rw [tensorPlacement_symm_inl, fold_symm_inl, extend_apply_placement]
    · rw [tensorPlacement_symm_inr, fold_symm_inr, extend_apply_of_ne d₁ c _ d₂ h₁₂,
        extend_apply_placement]
  · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
        hy _ ((tensorPlacement_symm_inl d₁ d₂ h₁₂ a).trans ha),
      Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
        hy _ ((tensorPlacement_symm_inr d₁ d₂ h₁₂ a).trans ha), id_eq]

/-- **Composing with the multiplication last** relabels the two copies `d₁ a` and `d₂ a` to
`c a`. -/
theorem toSym_comp_merge {P R : InterfaceCfg Sym} {j : P.symbols ↪ Sym}
    {c d₁ d₂ : R.symbols ↪ Sym} (h₁₂ : ∀ a b, d₁ a ≠ d₂ b)
    (hjd : ∀ a x, j a ≠ tensorPlacement d₁ d₂ h₁₂ x) (hjc : ∀ a b, j a ≠ c b)
    (hdc : ∀ x a, tensorPlacement d₁ d₂ h₁₂ x ≠ c a) (f : P ⟶ R ⊗ R) :
    toSym (sumElimEmbedding j c hjc) (f ≫ merge R) =
      CfgSeries.relabel (Function.extend d₁ c (Function.extend d₂ c id))
        (toSym (sumElimEmbedding j (tensorPlacement d₁ d₂ h₁₂) hjd) f) := by
  refine toSym_comp_eq_relabel_of_toSym_eq_exp j (tensorPlacement d₁ d₂ h₁₂) c hjd hjc hdc f
    (R ⊗ R).sign (tensorPlacement d₁ d₂ h₁₂) (fun x => c (fold R x))
    (toSym_wiresAlong _ c hdc (fold R) (sign_fold R)) (tensorPlacement d₁ d₂ h₁₂).injective rfl
    (fun x => Set.mem_range_self _)
    (fun t b h => congrArg (R ⊗ R).sign ((tensorPlacement d₁ d₂ h₁₂).injective h)) _
    (fun x => ?_) (fun y hy => ?_)
  · obtain ⟨z, rfl⟩ := (tensorSymbolsEquiv R R).symm.surjective x
    rcases z with a | a
    · rw [tensorPlacement_symm_inl, fold_symm_inl, extend_apply_placement]
    · rw [tensorPlacement_symm_inr, fold_symm_inr, extend_apply_of_ne d₁ c _ d₂ h₁₂,
        extend_apply_placement]
  · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
        hy _ ((tensorPlacement_symm_inl d₁ d₂ h₁₂ a).trans ha),
      Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
        hy _ ((tensorPlacement_symm_inr d₁ d₂ h₁₂ a).trans ha), id_eq]

/-- **The left counit law**: `Δ ≫ (ε ▷ R) = λ⁻¹`. -/
theorem expDiagonal_whiskerRight_emptyTest (R : InterfaceCfg Sym) :
    expDiagonal R ≫ emptyTest R ▷ R = (λ_ R).inv := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 4 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding (placementCopy E 0)
    (tensorPlacement unitPlacement (placementCopy E 1) (by disjoint_placements))
    (by disjoint_placements))
  rw [toSym_expDiagonal_comp (d₁ := placementCopy E 2) (d₂ := placementCopy E 3), ← tensorHom_id,
    toSym_tensorHom_at, toSym_emptyTest, toSym_id_at, one_mul, CfgSeries.relabel_exp_sum_wire,
    ← Category.id_comp (λ_ R).inv,
    toSym_comp_of_wiresAt (placementCopy E 0)
      (wiresAt_leftUnitor_hom (placementCopy E 1) (by disjoint_placements)).inv,
    toSym_id_at] <;> try disjoint_placements
  simp (disch := disjoint_placements) only [extend_apply_placement, extend_apply_of_ne, id_eq]

/-- **The right counit law**: `Δ ≫ (R ◁ ε) = ρ⁻¹`. -/
theorem expDiagonal_whiskerLeft_emptyTest (R : InterfaceCfg Sym) :
    expDiagonal R ≫ R ◁ emptyTest R = (ρ_ R).inv := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 4 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding (placementCopy E 0)
    (tensorPlacement (placementCopy E 1) unitPlacement (by disjoint_placements))
    (by disjoint_placements))
  rw [toSym_expDiagonal_comp (d₁ := placementCopy E 2) (d₂ := placementCopy E 3), ← id_tensorHom,
    toSym_tensorHom_at, toSym_emptyTest, toSym_id_at, mul_one, CfgSeries.relabel_exp_sum_wire,
    ← Category.id_comp (ρ_ R).inv,
    toSym_comp_of_wiresAt (placementCopy E 0)
      (wiresAt_rightUnitor_hom (placementCopy E 1) (by disjoint_placements)).inv,
    toSym_id_at] <;> try disjoint_placements
  simp (disch := disjoint_placements) only [extend_apply_placement, extend_apply_of_ne, id_eq]

/-- **Coassociativity**: `Δ ≫ (R ◁ Δ) = Δ ≫ (Δ ▷ R) ≫ α`. -/
theorem expDiagonal_whiskerLeft_expDiagonal (R : InterfaceCfg Sym) :
    expDiagonal R ≫ R ◁ expDiagonal R = expDiagonal R ≫ expDiagonal R ▷ R ≫ (α_ R R R).hom := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 6 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding (placementCopy E 0)
    (tensorPlacement (placementCopy E 1)
      (tensorPlacement (placementCopy E 2) (placementCopy E 3) (by disjoint_placements))
      (by disjoint_placements))
    (by disjoint_placements))
  rw [toSym_expDiagonal_comp (d₁ := placementCopy E 4) (d₂ := placementCopy E 5), ← id_tensorHom,
    toSym_tensorHom_at, toSym_id_at, toSym_expDiagonal,
    toSym_expDiagonal_comp (d₁ := placementCopy E 4) (d₂ := placementCopy E 5),
    toSym_comp_of_wiresAt _ (wiresAt_associator_hom (placementCopy E 1) (placementCopy E 2)
      (placementCopy E 3) (by disjoint_placements) (by disjoint_placements)
      (by disjoint_placements) (by disjoint_placements)),
    ← tensorHom_id, toSym_tensorHom_at, toSym_id_at, toSym_expDiagonal] <;> try disjoint_placements
  simp (disch := disjoint_placements) only [CfgSeries.exp_add, CfgSeries.relabel_mul,
    CfgSeries.relabel_exp_sum_wire, extend_apply_placement, extend_apply_of_ne, id_eq]
  ring

/-- **Cocommutativity**: `Δ ≫ β = Δ`. -/
theorem expDiagonal_braiding (R : InterfaceCfg Sym) :
    expDiagonal R ≫ (β_ R R).hom = expDiagonal R := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 3 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding (placementCopy E 0)
    (tensorPlacement (placementCopy E 1) (placementCopy E 2) (by disjoint_placements))
    (by disjoint_placements))
  rw [toSym_comp_of_wiresAt _ (wiresAt_braiding_hom (placementCopy E 2) (placementCopy E 1)
      (by disjoint_placements) (by disjoint_placements)),
    toSym_expDiagonal, toSym_expDiagonal, add_comm]
  disjoint_placements

/-- **The left unit law**: `(η ▷ R) ≫ μ = λ`. -/
theorem emptyPoint_whiskerRight_merge (R : InterfaceCfg Sym) :
    emptyPoint R ▷ R ≫ merge R = (λ_ R).hom := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 4 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding
    (tensorPlacement unitPlacement (placementCopy E 0) (by disjoint_placements))
    (placementCopy E 1) (by disjoint_placements))
  rw [toSym_comp_merge (d₁ := placementCopy E 2) (d₂ := placementCopy E 3), ← tensorHom_id,
    toSym_tensorHom_at, toSym_emptyPoint, toSym_id_at, one_mul, CfgSeries.relabel_exp_sum_wire,
    ← Category.comp_id (λ_ R).hom,
    toSym_wiresAt_comp _ (wiresAt_leftUnitor_hom (placementCopy E 0) (by disjoint_placements)),
    toSym_id_at] <;> try disjoint_placements
  simp (disch := disjoint_placements) only [extend_apply_placement, extend_apply_of_ne, id_eq]

/-- **The right unit law**: `(R ◁ η) ≫ μ = ρ`. -/
theorem whiskerLeft_emptyPoint_merge (R : InterfaceCfg Sym) :
    R ◁ emptyPoint R ≫ merge R = (ρ_ R).hom := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 4 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding
    (tensorPlacement (placementCopy E 0) unitPlacement (by disjoint_placements))
    (placementCopy E 1) (by disjoint_placements))
  rw [toSym_comp_merge (d₁ := placementCopy E 2) (d₂ := placementCopy E 3), ← id_tensorHom,
    toSym_tensorHom_at, toSym_emptyPoint, toSym_id_at, mul_one, CfgSeries.relabel_exp_sum_wire,
    ← Category.comp_id (ρ_ R).hom,
    toSym_wiresAt_comp _ (wiresAt_rightUnitor_hom (placementCopy E 0) (by disjoint_placements)),
    toSym_id_at] <;> try disjoint_placements
  simp (disch := disjoint_placements) only [extend_apply_placement, extend_apply_of_ne, id_eq]

/-- **Associativity**: `(μ ▷ R) ≫ μ = α ≫ (R ◁ μ) ≫ μ`. -/
theorem merge_whiskerRight_merge (R : InterfaceCfg Sym) :
    merge R ▷ R ≫ merge R = (α_ R R R).hom ≫ R ◁ merge R ≫ merge R := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 6 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding
    (tensorPlacement
      (tensorPlacement (placementCopy E 1) (placementCopy E 2) (by disjoint_placements))
      (placementCopy E 3) (by disjoint_placements))
    (placementCopy E 0) (by disjoint_placements))
  rw [toSym_comp_merge (d₁ := placementCopy E 4) (d₂ := placementCopy E 5), ← tensorHom_id,
    toSym_tensorHom_at, toSym_id_at, toSym_merge,
    toSym_wiresAt_comp _ (wiresAt_associator_hom (placementCopy E 1) (placementCopy E 2)
      (placementCopy E 3) (by disjoint_placements) (by disjoint_placements)
      (by disjoint_placements) (by disjoint_placements)),
    toSym_comp_merge (d₁ := placementCopy E 4) (d₂ := placementCopy E 5), ← id_tensorHom,
    toSym_tensorHom_at, toSym_id_at, toSym_merge] <;> try disjoint_placements
  simp (disch := disjoint_placements) only [CfgSeries.exp_add, CfgSeries.relabel_mul,
    CfgSeries.relabel_exp_sum_wire, extend_apply_placement, extend_apply_of_ne, id_eq]
  ring

/-- **Commutativity**: `β ≫ μ = μ`. -/
theorem braiding_merge (R : InterfaceCfg Sym) : (β_ R R).hom ≫ merge R = merge R := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 3 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding
    (tensorPlacement (placementCopy E 1) (placementCopy E 2) (by disjoint_placements))
    (placementCopy E 0) (by disjoint_placements))
  rw [toSym_wiresAt_comp _ (wiresAt_braiding_hom (placementCopy E 1) (placementCopy E 2)
      (by disjoint_placements) (by disjoint_placements)),
    toSym_merge, toSym_merge, add_comm]
  disjoint_placements

/-- `η ≫ ε = id_I`. -/
theorem emptyPoint_emptyTest (R : InterfaceCfg Sym) :
    emptyPoint R ≫ emptyTest R = 𝟙 (𝟙_ (InterfaceCfg Sym)) := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 1 × R.symbols) (∅ : Finset Sym)
  have : IsEmpty (𝟙_ (InterfaceCfg Sym)).symbols :=
    ⟨fun x => absurd x.2 (Finset.notMem_empty _)⟩
  apply toSym_injective (sumElimEmbedding unitPlacement unitPlacement (by disjoint_placements))
  rw [toSym_comp_at unitPlacement (placementCopy E 0) unitPlacement (by disjoint_placements)
      (by disjoint_placements) (by disjoint_placements),
    toSym_emptyPoint, toSym_emptyTest, one_mul, CfgSeries.expect_one, toSym_id_at,
    Fintype.sum_empty,
    CfgSeries.exp_zero]

/-- `η ≫ Δ = η_{R ⊗ R}`. -/
theorem emptyPoint_expDiagonal (R : InterfaceCfg Sym) :
    emptyPoint R ≫ expDiagonal R =
      (λ_ (𝟙_ (InterfaceCfg Sym))).inv ≫ (emptyPoint R ⊗ₘ emptyPoint R) := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 3 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding unitPlacement
    (tensorPlacement (placementCopy E 1) (placementCopy E 2) (by disjoint_placements))
    (by disjoint_placements))
  refine Eq.trans (b := (1 : CfgSeries Sym)) ?_ ?_
  · rw [toSym_comp_at unitPlacement (placementCopy E 0) _ (by disjoint_placements)
        (by disjoint_placements) (by disjoint_placements), toSym_emptyPoint, one_mul, expDiagonal,
      toSym_cowiresAlong]
    refine CfgSeries.expect_exp_sum_wire_of_sources _ _ _ (fun _ => Set.mem_range_self _)
      (fun x ⟨a, ha⟩ => tensorPlacement_ne (placementCopy_ne E (by decide))
        (placementCopy_ne E (by decide)) x a ha.symm) (fun x x' h => ?_)
    rw [← sign_fold, ← sign_fold, (placementCopy E 0).injective h]
  · rw [toSym_wiresAt_comp _ (wiresAt_leftUnitor_hom unitPlacement
        (by disjoint_placements)).inv, toSym_tensorHom_at, toSym_emptyPoint, toSym_emptyPoint,
      one_mul] <;>
      disjoint_placements

/-- `μ ≫ ε = ε_{R ⊗ R}`. -/
theorem merge_emptyTest (R : InterfaceCfg Sym) :
    merge R ≫ emptyTest R = (emptyTest R ⊗ₘ emptyTest R) ≫ (λ_ (𝟙_ (InterfaceCfg Sym))).hom := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 3 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding
    (tensorPlacement (placementCopy E 1) (placementCopy E 2) (by disjoint_placements))
    unitPlacement (by disjoint_placements))
  refine Eq.trans (b := (1 : CfgSeries Sym)) ?_ ?_
  · rw [toSym_comp_at _ (placementCopy E 0) unitPlacement (by disjoint_placements)
        (by disjoint_placements) (by disjoint_placements), toSym_emptyTest, mul_one, merge,
      toSym_wiresAlong]
    simp only [← CfgWires.wireConfiguration_flip ((R ⊗ R).sign _)]
    refine CfgSeries.expect_exp_sum_wire_of_sources _ _ _ (fun _ => Set.mem_range_self _)
      (fun x ⟨a, ha⟩ => tensorPlacement_ne (placementCopy_ne E (by decide))
        (placementCopy_ne E (by decide)) x a ha.symm) (fun x x' h => ?_)
    rw [← sign_fold, ← sign_fold, (placementCopy E 0).injective h]
  · rw [toSym_comp_of_wiresAt _ (wiresAt_leftUnitor_hom unitPlacement
        (by disjoint_placements)), toSym_tensorHom_at, toSym_emptyTest, toSym_emptyTest,
      one_mul] <;>
      disjoint_placements

/-- The tensor of two morphisms that read as the exponential of one wire into each placed symbol
of their codomains reads so too. -/
theorem toSym_tensorHom_eq_exp {R S R' S' : InterfaceCfg Sym} {iR : R.symbols ↪ Sym}
    {iS : S.symbols ↪ Sym} {iR' : R'.symbols ↪ Sym} {iS' : S'.symbols ↪ Sym}
    (hRS : ∀ a b, iR a ≠ iS b) (hRS' : ∀ a b, iR' a ≠ iS' b)
    (h : ∀ a b, tensorPlacement iR iS hRS a ≠ tensorPlacement iR' iS' hRS' b)
    (hRR' : ∀ a b, iR a ≠ iR' b) (hSS' : ∀ a b, iS a ≠ iS' b) {f : R ⟶ R'} {g : S ⟶ S'}
    (u : R'.symbols → Sym) (v : S'.symbols → Sym)
    (hf : toSym (sumElimEmbedding iR iR' hRR') f = CfgSeries.exp
      (∑ b, CfgSeries.single (CfgWires.wireConfiguration (R'.sign b) (u b) (iR' b)) 1))
    (hg : toSym (sumElimEmbedding iS iS' hSS') g = CfgSeries.exp
      (∑ b, CfgSeries.single (CfgWires.wireConfiguration (S'.sign b) (v b) (iS' b)) 1)) :
    toSym (sumElimEmbedding (tensorPlacement iR iS hRS) (tensorPlacement iR' iS' hRS') h)
        (f ⊗ₘ g) = CfgSeries.exp (∑ y, CfgSeries.single (CfgWires.wireConfiguration
          ((R' ⊗ S').sign y) (Sum.elim u v (tensorSymbolsEquiv R' S' y))
          (tensorPlacement iR' iS' hRS' y)) 1) := by
  rw [toSym_tensorHom_at hRS hRS' h hRR' hSS', hf, hg, ← CfgSeries.exp_add,
    sum_tensor_symbols]
  simp only [sign_tensor_symm_inl, sign_tensor_symm_inr, Equiv.apply_symm_apply, Sum.elim_inl,
    Sum.elim_inr, tensorPlacement_symm_inl, tensorPlacement_symm_inr]

/-- **Composing with two comultiplications first** relabels the copies `d₁ a` and `d₂ a` to
`c₁ a`, and the copies `d₃ a` and `d₄ a` to `c₂ a`. -/
theorem toSym_tensorHom_expDiagonal_comp {R Q : InterfaceCfg Sym}
    {c₁ c₂ d₁ d₂ d₃ d₄ : R.symbols ↪ Sym}
    {k : Q.symbols ↪ Sym} (h₁₂ : ∀ a b, c₁ a ≠ c₂ b) (h₁ : ∀ a b, d₁ a ≠ d₂ b)
    (h₂ : ∀ a b, d₃ a ≠ d₄ b)
    (hd : ∀ x y, tensorPlacement d₁ d₂ h₁ x ≠ tensorPlacement d₃ d₄ h₂ y)
    (hcd : ∀ x y, tensorPlacement c₁ c₂ h₁₂ x ≠
      tensorPlacement (tensorPlacement d₁ d₂ h₁) (tensorPlacement d₃ d₄ h₂) hd y)
    (hck : ∀ x b, tensorPlacement c₁ c₂ h₁₂ x ≠ k b)
    (hdk : ∀ y b,
      tensorPlacement (tensorPlacement d₁ d₂ h₁) (tensorPlacement d₃ d₄ h₂) hd y ≠ k b)
    (g : (R ⊗ R) ⊗ (R ⊗ R) ⟶ Q) :
    toSym (sumElimEmbedding (tensorPlacement c₁ c₂ h₁₂) k hck)
        ((expDiagonal R ⊗ₘ expDiagonal R) ≫ g) =
      CfgSeries.relabel (Function.extend d₁ c₁ (Function.extend d₂ c₁
          (Function.extend d₃ c₂ (Function.extend d₄ c₂ id))))
        (toSym (sumElimEmbedding
          (tensorPlacement (tensorPlacement d₁ d₂ h₁) (tensorPlacement d₃ d₄ h₂) hd) k hdk) g) := by
  have e₁ : ∀ x, tensorPlacement (tensorPlacement d₁ d₂ h₁) (tensorPlacement d₃ d₄ h₂) hd
      ((tensorSymbolsEquiv (R ⊗ R) (R ⊗ R)).symm (Sum.inl x)) = tensorPlacement d₁ d₂ h₁ x :=
    tensorPlacement_symm_inl _ _ hd
  have e₂ : ∀ x, tensorPlacement (tensorPlacement d₁ d₂ h₁) (tensorPlacement d₃ d₄ h₂) hd
      ((tensorSymbolsEquiv (R ⊗ R) (R ⊗ R)).symm (Sum.inr x)) = tensorPlacement d₃ d₄ h₂ x :=
    tensorPlacement_symm_inr _ _ hd
  have h₁₃ : ∀ a b, d₁ a ≠ d₃ b := fun a b h => hd _ _
    ((tensorPlacement_symm_inl d₁ d₂ h₁ a).trans
      (h.trans (tensorPlacement_symm_inl d₃ d₄ h₂ b).symm))
  have h₁₄ : ∀ a b, d₁ a ≠ d₄ b := fun a b h => hd _ _
    ((tensorPlacement_symm_inl d₁ d₂ h₁ a).trans
      (h.trans (tensorPlacement_symm_inr d₃ d₄ h₂ b).symm))
  have h₂₃ : ∀ a b, d₂ a ≠ d₃ b := fun a b h => hd _ _
    ((tensorPlacement_symm_inr d₁ d₂ h₁ a).trans
      (h.trans (tensorPlacement_symm_inl d₃ d₄ h₂ b).symm))
  have h₂₄ : ∀ a b, d₂ a ≠ d₄ b := fun a b h => hd _ _
    ((tensorPlacement_symm_inr d₁ d₂ h₁ a).trans
      (h.trans (tensorPlacement_symm_inr d₃ d₄ h₂ b).symm))
  have hc₁ : ∀ a x, c₁ a ≠ tensorPlacement d₁ d₂ h₁ x := fun a x h =>
    hcd _ _ (((tensorPlacement_symm_inl c₁ c₂ h₁₂ a).trans h).trans (e₁ x).symm)
  have hc₂ : ∀ a x, c₂ a ≠ tensorPlacement d₃ d₄ h₂ x := fun a x h =>
    hcd _ _ (((tensorPlacement_symm_inr c₁ c₂ h₁₂ a).trans h).trans (e₂ x).symm)
  refine toSym_comp_of_toSym_eq_exp (tensorPlacement c₁ c₂ h₁₂) _ k hcd hck hdk _ _ _
    (toSym_tensorHom_eq_exp h₁₂ hd hcd hc₁ hc₂ (fun x => c₁ (fold R x)) (fun x => c₂ (fold R x))
      (toSym_cowiresAlong c₁ _ hc₁ (fold R) (sign_fold R))
      (toSym_cowiresAlong c₂ _ hc₂ (fold R) (sign_fold R)))
    (Embedding.injective _) rfl (fun y => ?_) (fun t b h => by rw [(Embedding.injective _) h]) g _
    (fun y => ?_) (fun z hz => ?_)
  · generalize tensorSymbolsEquiv (R ⊗ R) (R ⊗ R) y = w
    rcases w with x | x
    · exact ⟨_, tensorPlacement_symm_inl c₁ c₂ h₁₂ (fold R x)⟩
    · exact ⟨_, tensorPlacement_symm_inr c₁ c₂ h₁₂ (fold R x)⟩
  · obtain ⟨w, rfl⟩ := (tensorSymbolsEquiv (R ⊗ R) (R ⊗ R)).symm.surjective y
    rcases w with x | x <;> obtain ⟨z, rfl⟩ := (tensorSymbolsEquiv R R).symm.surjective x <;>
      rcases z with a | a <;>
      simp (disch := disjoint_placements) only [e₁, e₂, tensorPlacement_symm_inl,
        tensorPlacement_symm_inr, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
        fold_symm_inl, fold_symm_inr, extend_apply_placement, extend_apply_of_ne]
  · rw [extend_apply_of_forall_ne _ _ _ fun a ha => hz _
        ((e₁ _).trans ((tensorPlacement_symm_inl d₁ d₂ h₁ a).trans ha)),
      extend_apply_of_forall_ne _ _ _ fun a ha => hz _
        ((e₁ _).trans ((tensorPlacement_symm_inr d₁ d₂ h₁ a).trans ha)),
      extend_apply_of_forall_ne _ _ _ fun a ha => hz _
        ((e₂ _).trans ((tensorPlacement_symm_inl d₃ d₄ h₂ a).trans ha)),
      extend_apply_of_forall_ne _ _ _ fun a ha => hz _
        ((e₂ _).trans ((tensorPlacement_symm_inr d₃ d₄ h₂ a).trans ha)), id_eq]

/-- **The bialgebra law**: `μ ≫ Δ = (Δ ⊗ Δ) ≫ tensorμ ≫ (μ ⊗ μ)`: merging two copies and then
splitting into two copies gives each pair of copies a wire. -/
theorem merge_expDiagonal (R : InterfaceCfg Sym) :
    merge R ≫ expDiagonal R =
      (expDiagonal R ⊗ₘ expDiagonal R) ≫ tensorμ R R R R ≫ (merge R ⊗ₘ merge R) := by
  obtain ⟨E, -⟩ := Interface.exists_embedding_avoid (Fin 9 × R.symbols) (∅ : Finset Sym)
  apply toSym_injective (sumElimEmbedding
    (tensorPlacement (placementCopy E 1) (placementCopy E 2) (by disjoint_placements))
    (tensorPlacement (placementCopy E 3) (placementCopy E 4) (by disjoint_placements))
    (by disjoint_placements))
  have hb := CfgSeries.expect_exp_sum_sum_wire_mul_exp_sum_sum_wire R.sign
    (placementCopy E 0).injective ![⇑(placementCopy E 1), ⇑(placementCopy E 2)]
    ![⇑(placementCopy E 3), ⇑(placementCopy E 4)]
    (fun i => by fin_cases i <;> exact placementCopy_ne E (by decide))
    (fun j => by fin_cases j <;> exact placementCopy_ne E (by decide))
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hb
  rw [toSym_comp_at _ (placementCopy E 0) _ (by disjoint_placements) (by disjoint_placements)
      (by disjoint_placements), toSym_merge, toSym_expDiagonal, hb,
    toSym_tensorHom_expDiagonal_comp (d₁ := placementCopy E 5) (d₂ := placementCopy E 6)
      (d₃ := placementCopy E 7) (d₄ := placementCopy E 8),
    toSym_wiresAt_comp _ (wiresAt_tensorμ (placementCopy E 5) (placementCopy E 6)
      (placementCopy E 7) (placementCopy E 8) (by disjoint_placements) (by disjoint_placements)
      (by disjoint_placements) (by disjoint_placements) (by disjoint_placements)
      (by disjoint_placements)),
    toSym_tensorHom_at, toSym_merge, toSym_merge] <;> try disjoint_placements
  simp (disch := disjoint_placements) only [CfgSeries.exp_add, CfgSeries.relabel_mul,
    CfgSeries.relabel_exp_sum_wire, extend_apply_placement, extend_apply_of_ne, id_eq]

/-- **`(R, [ ], e^{Δ_R})` is a comonoid of `Cfg`** (Paper III, Section 8); an instance in the
scope `InterfaceCfg.Bimonoid`. -/
@[instance_reducible]
noncomputable def comonObj (R : InterfaceCfg Sym) : ComonObj R where
  counit := emptyTest R
  comul := expDiagonal R
  counit_comul := expDiagonal_whiskerRight_emptyTest R
  comul_counit := expDiagonal_whiskerLeft_emptyTest R
  comul_assoc := expDiagonal_whiskerLeft_expDiagonal R

attribute [local instance] comonObj

/-- The comonoid `(R, [ ], e^{Δ_R})` is cocommutative; an instance in the scope
`InterfaceCfg.Bimonoid`. -/
theorem isCommComonObj (R : InterfaceCfg Sym) : IsCommComonObj R :=
  ⟨expDiagonal_braiding R⟩

/-- **`(R, [ ], μ_R)` is a monoid of `Cfg`**, with the merging of two copies `μ_R`; an instance
in the scope `InterfaceCfg.Bimonoid`. -/
@[instance_reducible]
noncomputable def monObj (R : InterfaceCfg Sym) : MonObj R where
  one := emptyPoint R
  mul := merge R
  one_mul := emptyPoint_whiskerRight_merge R
  mul_one := whiskerLeft_emptyPoint_merge R
  mul_assoc := merge_whiskerRight_merge R

attribute [local instance] monObj

/-- The monoid `(R, [ ], μ_R)` is commutative; an instance in the scope
`InterfaceCfg.Bimonoid`. -/
theorem isCommMonObj (R : InterfaceCfg Sym) : IsCommMonObj R :=
  ⟨braiding_merge R⟩

/-- **`R` is a bimonoid of `Cfg`**: the monoid `(R, [ ], μ_R)` and the comonoid
`(R, [ ], e^{Δ_R})`; an instance in the scope `InterfaceCfg.Bimonoid`. -/
@[instance_reducible]
noncomputable def bimonObj (R : InterfaceCfg Sym) : BimonObj R where
  toMonObj := monObj R
  toComonObj := comonObj R
  mul_comul := merge_expDiagonal R
  one_comul := emptyPoint_expDiagonal R
  mul_counit := merge_emptyTest R
  one_counit := emptyPoint_emptyTest R

end Tensor

end InterfaceCfg

/-! ### The scope of the bimonoid of an interface -/

namespace InterfaceCfg.Bimonoid

attribute [scoped instance] InterfaceCfg.comonObj InterfaceCfg.isCommComonObj
  InterfaceCfg.monObj InterfaceCfg.isCommMonObj InterfaceCfg.bimonObj

end InterfaceCfg.Bimonoid

end Contraction.AtOne
