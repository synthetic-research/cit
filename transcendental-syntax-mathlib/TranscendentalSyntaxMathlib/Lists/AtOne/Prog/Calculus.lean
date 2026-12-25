import TranscendentalSyntaxMathlib.ExecutionRules.Duality
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Rules

/-!
# Prog of the calculus

Paper III (Logic) at main bf83d994, Definition 2.7 (LOG-007), the category `Prog`, and
Theorem 2.8 (LOG-008), `Prog` is compact closed, for the series at 1 of the calculus.

**The category.** With the instance `SortedSeries.executionRules`
(`TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Rules.lean`), the category
`Contraction.Logic.Prog` of interfaces is built from the sorted series at 1: `CalculusProg Γ`.
Its objects are interfaces, finite types of ports with a sign each; a morphism `R → S` is a
sorted series at 1 over the ports of `R` and `S`, with term symbols in `Γ`, that lies on
`R* ⊗ S`. It is symmetric monoidal and every interface has its dual on both sides
(`CalculusProg.symmetricCategory`, `CalculusProg.rigidCategory`): Theorem 2.8 for the series at 1.
Its composite is the execution at 1 of the two morphisms placed side by side
(`CalculusProg.relabel_inl_comp_val`).

**Paper III's own series.** Paper III has one set `Sym` of symbols, for literals and inside terms
alike, and its interfaces are finite subsets of `Sym`. Sorting a configuration over `Sym` (the
symbols of literals to the left, those inside terms to the right) identifies the series at 1 over
`Sym` with the sorted series over `Sym ⊕ Sym` (`sortSeries`), and execution and relabelling along
any map go along (`sortSeries_execution`, `sortSeries_map`). For interfaces placed in `Sym` by
injections with disjoint images, a morphism `R → S` is a series at 1 over `Sym` that lies on
`R* ⊗ S`, and every such series is one, uniquely (`CalculusProg.homEquiv`); the composite is
Paper III's `g ∘ f := (f + g)_S`, computed in `Sym` (`CalculusProg.toSym_comp`).

Core declarations used: `Sign`, `Term`, `Literal`, `Item`. Package declarations used:
`Contraction.Logic.Prog`, `Contraction.Logic.Prog.comp_def`,
`Contraction.Logic.Prog.relabel_inl_comp`, `Contraction.Logic.Prog.compSeries`,
`Contraction.Logic.Prog.leftIn`, `Contraction.Logic.Prog.rightIn`,
`Contraction.Logic.Prog.homSign`, `Contraction.Logic.sumElimEmbedding`,
`Contraction.Logic.ExecutionRules.relabel_relabel`, `Contraction.Logic.ExecutionRules.relabel_congr`,
`Configuration`, `Configuration.heads`, `Configuration.mapSymbols`, `Series`, `Series.LiesOn`,
`Series.map`, `Series.execution`, `Series.execution_mapSymbols`, `Series.pushforward`.
-/

namespace Contraction

open TranscendentalSyntax AtOne

universe u

section OneSet

variable {Sym : Type u}

/-- **Sorting** a configuration over one set of symbols: the symbols of literals to the left, the
symbols inside terms to the right. -/
def Configuration.sort (E : Configuration Sym) : Configuration (Sym ⊕ Sym) :=
  E.mapSymbols Sum.inl Sum.inr

/-- Forgetting the sorts. -/
def Configuration.fold (E : Configuration (Sym ⊕ Sym)) : Configuration Sym :=
  E.mapSymbols (Sum.elim id id) (Sum.elim id id)

theorem Configuration.sort_injective : Function.Injective (Configuration.sort (Sym := Sym)) :=
  Configuration.mapSymbols_injective Sum.inl_injective Sum.inr_injective

/-- Sorting keeps the empty configuration. -/
theorem Configuration.sort_one : (1 : Configuration Sym).sort = 1 := by
  rw [Configuration.sort, Configuration.one_def, Configuration.mapSymbols_mk]
  rfl

theorem Configuration.fold_sort (E : Configuration Sym) : E.sort.fold = E := by
  rw [Configuration.sort, Configuration.fold, Configuration.mapSymbols_mapSymbols]
  exact Configuration.mapSymbols_id E

theorem Configuration.sorted_sort (E : Configuration Sym) : E.sort.Sorted := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  rw [Configuration.sort, Configuration.mapSymbols_mk, Configuration.sorted_mk]
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  cases y with
  | term t => exact Term.within_mapSymbols Sum.inr t
  | literal a => exact ⟨⟨a.symbol, rfl⟩, Term.within_mapSymbols Sum.inr a.arg⟩

theorem Configuration.sort_fold {E : Configuration (Sym ⊕ Sym)} (hE : E.Sorted) :
    E.fold.sort = E := by
  rw [Configuration.sort, Configuration.fold, Configuration.mapSymbols_mapSymbols,
    Configuration.mapSymbols_congr (α := Sym) (Γ := Sym) (S' := Sym ⊕ Sym)
      (φ := Sum.inl ∘ Sum.elim id id) (φ' := id) (ψ := Sum.inr ∘ Sum.elim id id) (ψ' := id) hE
      (fun _ => rfl) fun _ => rfl]
  exact Configuration.mapSymbols_id E

/-- The heads of a sorted configuration are the heads of the configuration, to the left. -/
theorem Configuration.heads_sort (E : Configuration Sym) :
    E.sort.heads = Prod.map id Sum.inl '' E.heads :=
  Configuration.heads_mapSymbols _ _ E

end OneSet

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax
open Function (Embedding)
open CategoryTheory Contraction.Logic

universe u

/-! ## Paper III's series are sorted series -/

section OneSet

variable {Sym : Type u}

/-- **Paper III's series at 1, in one set of symbols, are the sorted series over `Sym ⊕ Sym`**:
each configuration is sorted, the symbols of its literals to the left and those inside its terms
to the right. -/
noncomputable def sortSeries : Series Sym ≃+ SortedSeries Sym Sym where
  toFun σ := ⟨σ.pushforward Configuration.sort, mem_sortedSubmonoid.2 fun D hD => by
    obtain ⟨E, rfl, -⟩ := Series.exists_of_pushforward_ne_zero hD
    exact Configuration.sorted_sort E⟩
  invFun τ E := τ.1 E.sort
  left_inv σ := funext fun E =>
    Series.pushforward_apply_of_injective Configuration.sort_injective σ E
  right_inv τ := by
    apply Subtype.ext
    funext D
    show Series.pushforward Configuration.sort (fun E => τ.1 E.sort) D = τ.1 D
    by_cases hD : τ.1 D = 0
    · rw [hD]
      exact Series.pushforward_apply_eq_zero fun E hE => by
        show τ.1 E.sort = 0
        rw [hE, hD]
    · rw [← Configuration.sort_fold (τ.sorted hD)]
      exact Series.pushforward_apply_of_injective Configuration.sort_injective _ _
  map_add' σ τ := Subtype.ext (Series.pushforward_add _ σ τ)

theorem sortSeries_val (σ : Series Sym) :
    (sortSeries σ).1 = σ.pushforward Configuration.sort :=
  rfl

theorem sortSeries_symm_apply (τ : SortedSeries Sym Sym) (E : Configuration Sym) :
    sortSeries.symm τ E = τ.1 E.sort :=
  rfl

/-- **Sorting commutes with execution**: Paper III's `σ_R` is the execution of the sorted series
on `R`, by `Series.execution_mapSymbols` for the injections `Sum.inl` of heads and `Sum.inr` of
the symbols inside terms. -/
theorem sortSeries_execution [DecidableEq Sym] (σ : Series Sym) (R : Set Sym) :
    sortSeries (σ.execution R) = SortedSeries.execute R (sortSeries σ) := by
  classical
  apply Subtype.ext
  rw [SortedSeries.execute_val, sortSeries_val, sortSeries_val]
  exact (Series.execution_mapSymbols Sum.inl_injective Sum.inr_injective σ R).symm

/-- **Sorting commutes with relabelling along any map** (Paper III at main bf83d994, the
paragraph on relabelling after Lemma 2.6 (LOG-006)): Paper III's relabelling of heads, merging
included, is `SortedSeries.mapHeads`. -/
theorem sortSeries_map (ρ : Sym → Sym) (σ : Series Sym) :
    sortSeries (σ.map ρ) = SortedSeries.mapHeads ρ (sortSeries σ) := by
  apply Subtype.ext
  rw [sortSeries_val, SortedSeries.mapHeads_val, sortSeries_val]
  show Series.pushforward _ (Series.pushforward (Configuration.relabel ρ) σ) = _
  rw [Series.pushforward_pushforward, Series.pushforward_pushforward]
  congr 1
  funext E
  rw [Function.comp_apply, Function.comp_apply, Configuration.sort, Configuration.sort,
    Configuration.relabel_eq_mapSymbols, Configuration.mapSymbols_mapSymbols,
    Configuration.mapSymbols_mapSymbols]
  rfl

theorem sortSeries_symm_execute [DecidableEq Sym] (R : Set Sym) (τ : SortedSeries Sym Sym) :
    sortSeries.symm (ExecutionRules.execute R τ) = (sortSeries.symm τ).execution R := by
  apply sortSeries.injective
  rw [AddEquiv.apply_symm_apply, sortSeries_execution, AddEquiv.apply_symm_apply]
  rfl

end OneSet

/-! ## The category -/

/-- **Prog of the calculus** (Paper III at main bf83d994, Definition 2.7 (LOG-007)): interfaces,
finite types of ports with a sign each, and as morphisms `R → S` the sorted series at 1 over the
ports of `R` and `S`, with term symbols in `Γ`, that lie on `R* ⊗ S`. -/
abbrev CalculusProg (Γ : Type u) := Prog (SortedSeries Γ)

namespace CalculusProg

/-- **Prog of the calculus is symmetric monoidal** (Paper III at main bf83d994, Theorem 2.8
(LOG-008)), with the tensor product `R ⊗ S`, `f ⊗ g := f + g` and the unit `I`. -/
noncomputable abbrev symmetricCategory (Γ : Type u) : SymmetricCategory (CalculusProg Γ) :=
  inferInstance

/-- **Prog of the calculus is compact closed** (Paper III at main bf83d994, Theorem 2.8
(LOG-008)): every interface `R` has `R*` as its dual on both sides, with Paper III's `cup_R` and
`cap_R`. With `symmetricCategory`, this is Theorem 2.8 for the series at 1, its clause on
scalars aside. -/
noncomputable abbrev rigidCategory (Γ : Type u) : RigidCategory (CalculusProg Γ) :=
  inferInstance

variable {Γ : Type u} {R S Q : CalculusProg Γ}

/-- **Composition is execution at 1** (Paper III at main bf83d994, Definition 2.7 (LOG-007),
`g ∘ f := (f + g)_S`): placed in `(R ⊕ Q) ⊕ S`, the composite is the execution at 1, on the
heads of `S`, of the sum of the two morphisms placed there. -/
theorem relabel_inl_comp_val [DecidableEq (((R.ports ⊕ Q.ports) ⊕ S.ports) ⊕ Γ)] (f : R ⟶ S)
    (g : S ⟶ Q) :
    (ExecutionRules.relabel Embedding.inl (f ≫ g).series).1 =
      ((ExecutionRules.relabel (Prog.leftIn R S Q) f.series).1 +
        (ExecutionRules.relabel (Prog.rightIn R S Q) g.series).1).execution
          (Sum.inl '' Set.range Sum.inr) := by
  rw [Prog.comp_def, Prog.relabel_inl_comp]
  exact SortedSeries.execute_val _ _

end CalculusProg

/-! ## Morphisms in one set of symbols -/

namespace CalculusProg

variable {Sym : Type u} {R S Q : CalculusProg Sym}

/-- **A morphism read in one set of symbols**: along an injection `i` of the ports of `R` and `S`
into `Sym`, a morphism `R → S` is a series at 1 over `Sym`, Paper III's own. -/
noncomputable def toSym (i : R.ports ⊕ S.ports ↪ Sym) (f : R ⟶ S) : Series Sym :=
  sortSeries.symm (ExecutionRules.relabel i f.series)

/-- The signed symbols of `R* ⊗ S`, placed in `Sym` along `i`. -/
def homHeads (i : R.ports ⊕ S.ports ↪ Sym) : Set (Sign × Sym) :=
  {p | ∃ x, i x = p.2 ∧ p.1 = Prog.homSign R S x}

theorem hasLiteral_of_toSym {i : R.ports ⊕ S.ports ↪ Sym} {f : R ⟶ S} {E : Configuration Sym}
    (hE : toSym i f E ≠ 0) {p : Sign × Sym} (hp : p ∈ E.heads) :
    ExecutionRules.HasLiteral (ExecutionRules.relabel i f.series) p.2 p.1 :=
  ⟨E.sort, hE, by
    rw [Configuration.heads_sort]
    exact ⟨p, hp, rfl⟩⟩

/-- A morphism read in `Sym` lies on `R* ⊗ S`. -/
theorem toSym_liesOn (i : R.ports ⊕ S.ports ↪ Sym) (f : R ⟶ S) :
    (toSym i f).LiesOn (homHeads i) := by
  intro E hE p hp
  obtain ⟨x, hx, hs⟩ := (ExecutionRules.hasLiteral_relabel i).1 (hasLiteral_of_toSym hE hp)
  exact ⟨x, hx, f.liesOn x p.1 hs⟩

theorem toSym_injective (i : R.ports ⊕ S.ports ↪ Sym) :
    Function.Injective (toSym i : (R ⟶ S) → Series Sym) := fun _ _ h =>
  Prog.hom_ext (ExecutionRules.relabel_injective i (sortSeries.symm.injective h))

/-- Every series at 1 over `Sym` that lies on `R* ⊗ S` is a morphism `R → S`. -/
theorem exists_toSym (i : R.ports ⊕ S.ports ↪ Sym) {σ : Series Sym}
    (hσ : σ.LiesOn (homHeads i)) : ∃ f : R ⟶ S, toSym i f = σ := by
  have hhead : ∀ b s, ExecutionRules.HasLiteral (sortSeries σ) b s → (s, b) ∈ homHeads i := by
    rintro b s ⟨D, hD, hp⟩
    obtain ⟨E, rfl, hE⟩ := Series.exists_of_pushforward_ne_zero hD
    rw [Configuration.heads_sort] at hp
    obtain ⟨⟨s', b'⟩, hb, hq⟩ := hp
    simp only [Prod.map, id, Prod.mk.injEq, Sum.inl.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact hσ E hE hb
  obtain ⟨τ, hτ⟩ := ExecutionRules.exists_relabel i (sortSeries σ) fun b s h => by
    obtain ⟨x, hx, -⟩ := hhead b s h
    exact ⟨x, hx⟩
  refine ⟨⟨τ, fun x s h => ?_⟩, ?_⟩
  · have h' : ExecutionRules.HasLiteral (sortSeries σ) (i x) s := by
      rw [← hτ]
      exact (ExecutionRules.hasLiteral_relabel i).2 ⟨x, rfl, h⟩
    obtain ⟨x', hx', hs⟩ := hhead _ _ h'
    rw [i.injective hx'] at hs
    exact hs
  · show sortSeries.symm (ExecutionRules.relabel i τ) = σ
    rw [hτ, AddEquiv.symm_apply_apply]

/-- **The morphisms `R → S` are Paper III's** (Paper III at main bf83d994, Definition 2.7
(LOG-007)): for interfaces placed in `Sym` by an injection `i`, the morphisms `R → S` are the
series at 1 over `Sym` that lie on `R* ⊗ S`. -/
noncomputable def homEquiv (i : R.ports ⊕ S.ports ↪ Sym) :
    (R ⟶ S) ≃ {σ : Series Sym // σ.LiesOn (homHeads i)} :=
  Equiv.ofBijective (fun f => ⟨toSym i f, toSym_liesOn i f⟩)
    ⟨fun _ _ h => toSym_injective i (congrArg Subtype.val h), fun σ => by
      obtain ⟨f, hf⟩ := exists_toSym i σ.2
      exact ⟨f, Subtype.ext hf⟩⟩

/-- **The composite is Paper III's `g ∘ f := (f + g)_S`, computed in `Sym`** (Paper III at main
bf83d994, Definition 2.7 (LOG-007)): for interfaces placed in `Sym` with pairwise disjoint
images, the composite read in `Sym` is the execution at 1 on the symbols of `S` of the sum of the
two morphisms read in `Sym`. -/
theorem toSym_comp [DecidableEq Sym] (iR : R.ports ↪ Sym) (iS : S.ports ↪ Sym)
    (iQ : Q.ports ↪ Sym) (hRS : ∀ a b, iR a ≠ iS b) (hRQ : ∀ a b, iR a ≠ iQ b)
    (hSQ : ∀ a b, iS a ≠ iQ b) (f : R ⟶ S) (g : S ⟶ Q) :
    toSym (sumElimEmbedding iR iQ hRQ) (f ≫ g) =
      (toSym (sumElimEmbedding iR iS hRS) f + toSym (sumElimEmbedding iS iQ hSQ) g).execution
        (Set.range iS) := by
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
  show sortSeries.symm (ExecutionRules.relabel κ (ExecutionRules.execute (Set.range Sum.inr)
    (ExecutionRules.relabel (Prog.leftIn R S Q) f.series +
      ExecutionRules.relabel (Prog.rightIn R S Q) g.series))) = _
  rw [ExecutionRules.relabel_execute, map_add, ExecutionRules.relabel_relabel,
    ExecutionRules.relabel_relabel, hS, ExecutionRules.relabel_congr hl,
    ExecutionRules.relabel_congr hr, sortSeries_symm_execute, map_add]

end CalculusProg

end Contraction.AtOne
