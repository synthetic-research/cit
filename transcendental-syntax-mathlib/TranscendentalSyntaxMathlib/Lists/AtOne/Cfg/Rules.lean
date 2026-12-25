import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Wires

/-!
# Series at 1 under the product satisfy the rules of execution

Paper III (Logic) at main 0e8f3800, Section 8: the category `Cfg` of Theorem 8.3 (LOG-127) has
the composite `Z' ∘ Z := E_S[Z · Z']`, the identity `id_R := e^{w_R}` and the tensor product
`Z ⊗ Z' := Z · Z'`. This module makes the series at 1, with the product in place of the sum, an
instance of the class `Contraction.Logic.ExecutionRules`
(`TranscendentalSyntaxMathlib/ExecutionRules/Rules.lean`). The construction of `Prog` from the
rules (`TranscendentalSyntaxMathlib/ExecutionRules/`) then builds `Cfg`: Paper III's proof of
Theorem 2.8 applies to `Cfg` as it stands, because `Cfg` satisfies its rules.

* **Series** (`SortedCfgSeries Γ α`): the sorted series at 1 over `α ⊕ Γ`, as for `Prog`
  (`SortedSeries`), under the product, with `[ ]` as unit. The "sum" of the class is the product
  of series, and its "zero" is the series `[ ]` of weight `1`.
* **Execution** (`SortedCfgSeries.execute`): the expectation `E_R` on the heads in `R`.
* **Wires** (`SortedCfgSeries.wire`): the exponential `e^{[a⁻(y), b⁺(y)]}` of the wire of `Prog`.
* **The rules.** Relabelling, literals, restriction and the literals of wires come from those of
  `SortedSeries`, on the same sorted series (`SortedCfgSeries.toSorted`); support from the
  support of the expectation (`CfgSeries.exists_of_expect_ne_zero`); staging (X2) and independent
  parts (X3) from (E1) and (E2) (`CfgSeries.expect_mul_of_supportedOn`,
  `CfgSeries.expect_expect`); relabelling from `CfgSeries.pushforward_expect`; and the identity
  law from `CfgSeries.expect_single_mul_prod_exp_wire`.

Package declarations used: `Contraction.Logic.ExecutionRules`, `Contraction.Logic.signedWire`,
`SortedSeries`, `SortedSeries.mapHeads`, `SortedSeries.mapHeads_id`, `SortedSeries.mapHeads_comp`,
`SortedSeries.mapHeads_injective`, `SortedSeries.hasLiteral_mapHeads`,
`SortedSeries.exists_mapHeads`, `SortedSeries.wireConfiguration`, `SortedSeries.hasLiteral_wire`,
`SortedSeries.moveCopy`, `Configuration.Sorted`, `Configuration.mapSymbols_congr`.
-/

namespace Contraction

open TranscendentalSyntax AtOne

universe u

section Sorted

variable {α Γ : Type u}

theorem Configuration.sorted_one : (1 : Configuration (α ⊕ Γ)).Sorted := by
  rw [Configuration.one_def, Configuration.sorted_mk]
  intro x hx
  cases hx

theorem Configuration.Sorted.mul {E E' : Configuration (α ⊕ Γ)} (hE : E.Sorted)
    (hE' : E'.Sorted) : (E * E').Sorted := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  obtain ⟨L', rfl⟩ := Configuration.mk_surjective E'
  rw [Configuration.mk_mul_mk, Configuration.mulRep, Configuration.sorted_mk]
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hE x hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact Item.sorted_rename_iff.2 (hE' y hy)

end Sorted

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open Function (Embedding)
open scoped ENNReal

universe u

variable (Γ : Type u) in
/-- The sorted series at 1 over `α ⊕ Γ` under the product, with `[ ]` as unit. -/
def sortedCfgSubmonoid (α : Type u) : Submonoid (CfgSeries (α ⊕ Γ)) where
  carrier := {σ | σ.SupportedOn Configuration.Sorted}
  mul_mem' hσ hτ := CfgSeries.SupportedOn.mul (fun _ _ => Configuration.Sorted.mul) hσ hτ
  one_mem' := CfgSeries.supportedOn_one Configuration.sorted_one

/-- **Sorted series under the product** over `α`, with the term symbols `Γ`: the sorted series at
1 over `α ⊕ Γ`, with the product of series as the sum of the class `ExecutionRules` and the series
`[ ]` as its zero. -/
abbrev SortedCfgSeries (Γ α : Type u) : Type u := Additive (sortedCfgSubmonoid Γ α)

namespace SortedCfgSeries

variable {Γ α β γ : Type u}

/-- The series at 1 of a sorted series. -/
def val (σ : SortedCfgSeries Γ α) : CfgSeries (α ⊕ Γ) :=
  (Additive.toMul σ : sortedCfgSubmonoid Γ α).1

/-- A series at 1 with sorted configurations, as a sorted series. -/
def mk (σ : CfgSeries (α ⊕ Γ)) (h : σ.SupportedOn Configuration.Sorted) :
    SortedCfgSeries Γ α :=
  Additive.ofMul ⟨σ, h⟩

@[simp] theorem val_mk (σ : CfgSeries (α ⊕ Γ)) (h : σ.SupportedOn Configuration.Sorted) :
    (mk σ h : SortedCfgSeries Γ α).val = σ :=
  rfl

theorem sorted (σ : SortedCfgSeries Γ α) : σ.val.SupportedOn Configuration.Sorted :=
  (Additive.toMul σ : sortedCfgSubmonoid Γ α).2

@[ext] theorem ext {σ τ : SortedCfgSeries Γ α} (h : σ.val = τ.val) : σ = τ :=
  Additive.toMul.injective (Subtype.ext h)

theorem val_add (σ τ : SortedCfgSeries Γ α) : (σ + τ).val = σ.val * τ.val :=
  rfl

theorem val_zero : (0 : SortedCfgSeries Γ α).val = 1 :=
  rfl

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → SortedCfgSeries Γ α) :
    (∑ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
  simp only [val, toMul_sum, Submonoid.coe_finsetProd]

/-! ### The same series with the sum -/

/-- The same sorted series, read with the sum of series (`SortedSeries`). -/
def toSorted (σ : SortedCfgSeries Γ α) : SortedSeries Γ α :=
  ⟨CfgSeries.toSeries σ.val, mem_sortedSubmonoid.2 σ.sorted⟩

theorem toSorted_injective :
    Function.Injective (toSorted : SortedCfgSeries Γ α → SortedSeries Γ α) :=
  fun _ _ h => ext (congrArg Subtype.val h)

/-- A sorted series read with the product. -/
def ofSorted (τ : SortedSeries Γ α) : SortedCfgSeries Γ α :=
  mk (CfgSeries.ofSeries τ.1) τ.2

theorem toSorted_ofSorted (τ : SortedSeries Γ α) : toSorted (ofSorted τ) = τ :=
  rfl

/-! ### Literals -/

/-- A sorted series *has a literal* with the symbol `a` and the sign `s` when one of its
configurations of nonzero weight has the head `(s, a)`. -/
def HasLiteral (σ : SortedCfgSeries Γ α) (a : α) (s : Sign) : Prop :=
  ∃ E, σ.val E ≠ 0 ∧ (s, Sum.inl a) ∈ E.heads

theorem hasLiteral_toSorted {σ : SortedCfgSeries Γ α} {a : α} {s : Sign} :
    SortedSeries.HasLiteral (toSorted σ) a s ↔ HasLiteral σ a s :=
  Iff.rfl

theorem not_hasLiteral_zero (a : α) (s : Sign) : ¬HasLiteral (0 : SortedCfgSeries Γ α) a s := by
  rintro ⟨E, hE, hp⟩
  rw [val_zero] at hE
  by_cases h : E = 1
  · subst h
    rw [Configuration.heads_one] at hp
    exact hp
  · exact hE (CfgSeries.one_apply_of_ne h)

theorem hasLiteral_add {σ τ : SortedCfgSeries Γ α} {a : α} {s : Sign}
    (h : HasLiteral (σ + τ) a s) : HasLiteral σ a s ∨ HasLiteral τ a s := by
  obtain ⟨E, hE, hp⟩ := h
  rw [val_add] at hE
  obtain ⟨K, K', rfl, hK, hK'⟩ := CfgSeries.exists_of_mul_ne_zero hE
  rw [Configuration.heads_mul] at hp
  rcases hp with hp | hp
  · exact Or.inl ⟨K, hK, hp⟩
  · exact Or.inr ⟨K', hK', hp⟩

/-- No literal on `R`, read on the configurations. -/
theorem supportedOn_free {σ : SortedCfgSeries Γ α} {R : Set α}
    (h : ∀ a ∈ R, ∀ s, ¬HasLiteral σ a s) :
    σ.val.SupportedOn (Configuration.Free (Sum.inl '' R)) := fun E hE => by
  rw [Configuration.free_iff_heads]
  rintro ⟨s, c⟩ hp ⟨a, ha, rfl⟩
  exact h a ha s ⟨E, hE, hp⟩

/-! ### Relabelling heads -/

/-- Moving the heads of configurations along `f`, terms left alone. -/
abbrev headMap (f : α → β) : Configuration (α ⊕ Γ) → Configuration (β ⊕ Γ) :=
  Configuration.mapSymbols (Sum.map f id) (Sum.map f id)

theorem headMap_mul (f : α → β) (E E' : Configuration (α ⊕ Γ)) :
    headMap f (E * E') = headMap f E * headMap f E' :=
  Configuration.mapSymbols_mul _ _ E E'

theorem headMap_one (f : α → β) : headMap (Γ := Γ) f 1 = 1 :=
  Configuration.mapSymbols_one _ _

theorem sorted_pushforward_headMap (f : α → β) (σ : SortedCfgSeries Γ α) :
    (CfgSeries.pushforward (headMap f) σ.val).SupportedOn Configuration.Sorted := fun D hD => by
  obtain ⟨E, rfl, hE⟩ := Series.exists_of_pushforward_ne_zero hD
  exact (Configuration.sorted_mapSymbols_iff f E).2 (σ.sorted E hE)

/-- **Relabelling** a sorted series along a map `f` of the symbols of literals: the image of its
configurations. It keeps the product and `[ ]`. -/
noncomputable def mapHeads (f : α → β) : SortedCfgSeries Γ α →+ SortedCfgSeries Γ β where
  toFun σ := mk (CfgSeries.pushforward (headMap f) σ.val) (sorted_pushforward_headMap f σ)
  map_zero' := ext (CfgSeries.pushforward_one (headMap_one f))
  map_add' σ τ := ext (CfgSeries.pushforward_mul (headMap_mul f) σ.val τ.val)

theorem mapHeads_val (f : α → β) (σ : SortedCfgSeries Γ α) :
    (mapHeads f σ).val = CfgSeries.pushforward (headMap f) σ.val :=
  rfl

theorem toSorted_mapHeads (f : α → β) (σ : SortedCfgSeries Γ α) :
    toSorted (mapHeads f σ) = SortedSeries.mapHeads f (toSorted σ) :=
  rfl

theorem mapHeads_id (σ : SortedCfgSeries Γ α) : mapHeads id σ = σ :=
  toSorted_injective (by rw [toSorted_mapHeads, SortedSeries.mapHeads_id])

theorem mapHeads_comp (f : α → β) (g : β → γ) (σ : SortedCfgSeries Γ α) :
    mapHeads (g ∘ f) σ = mapHeads g (mapHeads f σ) :=
  toSorted_injective (by
    rw [toSorted_mapHeads, toSorted_mapHeads, toSorted_mapHeads, SortedSeries.mapHeads_comp])

theorem mapHeads_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (mapHeads f : SortedCfgSeries Γ α → SortedCfgSeries Γ β) := fun σ τ h =>
  toSorted_injective (SortedSeries.mapHeads_injective hf (by
    rw [← toSorted_mapHeads, ← toSorted_mapHeads, h]))

theorem hasLiteral_mapHeads {f : α → β} (hf : Function.Injective f) {σ : SortedCfgSeries Γ α}
    {b : β} {s : Sign} : HasLiteral (mapHeads f σ) b s ↔ ∃ a, f a = b ∧ HasLiteral σ a s := by
  rw [← hasLiteral_toSorted, toSorted_mapHeads, SortedSeries.hasLiteral_mapHeads hf]
  rfl

theorem exists_mapHeads {f : α → β} (hf : Function.Injective f) (σ : SortedCfgSeries Γ β)
    (h : ∀ b s, HasLiteral σ b s → b ∈ Set.range f) : ∃ τ, mapHeads f τ = σ := by
  obtain ⟨τ, hτ⟩ := SortedSeries.exists_mapHeads hf (toSorted σ) h
  exact ⟨ofSorted τ, toSorted_injective (by rw [toSorted_mapHeads, toSorted_ofSorted, hτ])⟩

/-! ### Wires -/

theorem sorted_wireConfiguration (a b : α) :
    (SortedSeries.wireConfiguration (Γ := Γ) a b).Sorted :=
  (SortedSeries.wire (Γ := Γ) a b).2 _ (by
    rw [SortedSeries.wire_val]
    exact (Series.single_apply_ne_zero_iff one_ne_zero).2 rfl)

/-- **The wire** of `Cfg`: the exponential `e^{[a⁻(y), b⁺(y)]}` of the wire of `Prog`
(Paper III at main 0e8f3800, Section 8, `id_R := e^{w_R}`). -/
noncomputable def wire (a b : α) : SortedCfgSeries Γ α :=
  mk (CfgSeries.exp (CfgSeries.single (SortedSeries.wireConfiguration a b) 1))
    (CfgSeries.SupportedOn.exp (fun _ _ => Configuration.Sorted.mul) Configuration.sorted_one
      (CfgSeries.supportedOn_single (sorted_wireConfiguration a b) 1))

theorem wire_val (a b : α) :
    (wire a b : SortedCfgSeries Γ α).val =
      CfgSeries.exp (CfgSeries.single (SortedSeries.wireConfiguration a b) 1) :=
  rfl

theorem mapHeads_wire (f : α → β) (a b : α) :
    mapHeads f (wire a b : SortedCfgSeries Γ α) = wire (f a) (f b) := by
  apply ext
  rw [mapHeads_val, wire_val, wire_val, CfgSeries.pushforward_exp (headMap_mul f) (headMap_one f),
    CfgSeries.pushforward_single]
  rfl

theorem hasLiteral_wire {a b c : α} {s : Sign}
    (h : HasLiteral (wire a b : SortedCfgSeries Γ α) c s) :
    (c = a ∧ s = .neg) ∨ (c = b ∧ s = .pos) := by
  obtain ⟨E, hE, hp⟩ := h
  set W := SortedSeries.wireConfiguration (Γ := Γ) a b
  have hsub : (CfgSeries.exp (CfgSeries.single W 1)).SupportedOn fun E => E.heads ⊆ W.heads :=
    CfgSeries.SupportedOn.exp (P := fun E => E.heads ⊆ W.heads) (fun K K' hK hK' => by
        show (K * K').heads ⊆ W.heads
        rw [Configuration.heads_mul]
        exact Set.union_subset hK hK')
      (by
        show (1 : Configuration (α ⊕ Γ)).heads ⊆ W.heads
        rw [Configuration.heads_one]
        exact Set.empty_subset _)
      (CfgSeries.supportedOn_single (P := fun E => E.heads ⊆ W.heads) (Set.Subset.refl _) 1)
  refine SortedSeries.hasLiteral_wire (Γ := Γ) ⟨_, ?_, hsub E hE hp⟩
  rw [SortedSeries.wire_val]
  exact (Series.single_apply_ne_zero_iff one_ne_zero).2 rfl

/-- The wire of the sign `s` from `x` to `y` is the exponential of the wire configuration of that
sign. -/
theorem signedWire_val (s : Sign) (x y : α) :
    (Logic.signedWire (wire (Γ := Γ)) s x y).val =
      CfgSeries.exp
        (CfgSeries.single (CfgWires.wireConfiguration s (Sum.inl x) (Sum.inl y)) 1) := by
  cases s with
  | pos => rfl
  | neg =>
    show CfgSeries.exp (CfgSeries.single (SortedSeries.wireConfiguration y x) 1) = _
    rw [SortedSeries.wireConfiguration, CfgWires.wireConfiguration,
      Configuration.mk_perm (List.Perm.swap _ _ [])]
    rfl

/-! ### Execution -/

/-- **The execution** of a sorted series on a set `R` of head symbols: the expectation on the
heads in `R` (Paper III at main 0e8f3800, Section 8, before Definition 8.1). -/
noncomputable def execute (R : Set α) (σ : SortedCfgSeries Γ α) : SortedCfgSeries Γ α :=
  mk (CfgSeries.expect (Sum.inl '' R) σ.val) (CfgSeries.SupportedOn.expect_sorted σ.sorted)

theorem execute_val (R : Set α) (σ : SortedCfgSeries Γ α) :
    (execute R σ).val = CfgSeries.expect (Sum.inl '' R) σ.val :=
  rfl

theorem hasLiteral_execute {R : Set α} {σ : SortedCfgSeries Γ α} {a : α} {s : Sign}
    (h : HasLiteral (execute R σ) a s) : a ∉ R ∧ HasLiteral σ a s := by
  obtain ⟨D, hD, hp⟩ := h
  obtain ⟨K, hK, hDK⟩ := CfgSeries.exists_of_expect_ne_zero hD
  exact ⟨fun ha => Configuration.free_iff_heads.1 (free_of_mem_support_expectCount hDK) _ hp
    ⟨a, ha, rfl⟩, K, hK, heads_subset_of_mem_support_expectCount hDK hp⟩

theorem execute_empty (σ : SortedCfgSeries Γ α) : execute ∅ σ = σ := by
  apply ext
  rw [execute_val, Set.image_empty, CfgSeries.expect_empty]

/-- **Staging (X2)**, from (E1) and (E2). -/
theorem execute_add_execute (R S : Set α) (σ τ : SortedCfgSeries Γ α)
    (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    execute S (execute R σ + τ) = execute (R ∪ S) (σ + τ) := by
  apply ext
  simp only [execute_val, val_add]
  rw [Set.image_union, ← CfgSeries.expect_expect, mul_comm σ.val,
    CfgSeries.expect_mul_of_supportedOn (supportedOn_free hτ), mul_comm τ.val]

/-- **Independent parts (X3)**, from (E1) and (E2). -/
theorem execute_union (R S : Set α) (σ τ : SortedCfgSeries Γ α)
    (hσ : ∀ a ∈ S, ∀ s, ¬HasLiteral σ a s) (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    execute (R ∪ S) (σ + τ) = execute R σ + execute S τ := by
  apply ext
  simp only [execute_val, val_add]
  rw [Set.image_union, ← CfgSeries.expect_expect, mul_comm σ.val,
    CfgSeries.expect_mul_of_supportedOn (supportedOn_free hτ), mul_comm τ.val,
    CfgSeries.expect_mul_of_supportedOn (supportedOn_free hσ).expect_free]

theorem mapHeads_execute {f : α → β} (hf : Function.Injective f) (R : Set α)
    (σ : SortedCfgSeries Γ α) : mapHeads f (execute R σ) = execute (f '' R) (mapHeads f σ) := by
  apply ext
  have himg : (Sum.inl '' (f '' R) : Set (β ⊕ Γ)) = Sum.map f id '' (Sum.inl '' R) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [mapHeads_val, execute_val, execute_val, mapHeads_val, himg,
    CfgSeries.pushforward_expect (SortedSeries.injective_sumMap hf)
      (SortedSeries.injective_sumMap hf)]

/-! ### The identity law -/

/-- **The identity law** for sorted series under the product (Paper III at main 0e8f3800,
Section 8, the proof of Theorem 8.3, (E3) for the identity): executing the first copy of `T`
beside the exponentials of the wires to the second copy relabels, weights kept. -/
theorem execute_add_wires {X T : Type u} [Fintype T] (σ : SortedCfgSeries Γ (X ⊕ T))
    (s : T → Sign) (hs : ∀ t s', HasLiteral σ (Sum.inr t) s' → s' = s t) :
    execute (Set.range fun t : T => (Sum.inl (Sum.inr t) : (X ⊕ T) ⊕ T))
        (mapHeads Sum.inl σ + ∑ t, Logic.signedWire wire (s t)
          (Sum.inl (Sum.inr t)) (Sum.inr t)) =
      mapHeads (Sum.map Sum.inl id) σ := by
  have ha : Function.Injective fun t : T =>
      (Sum.inl (Sum.inl (Sum.inr t)) : ((X ⊕ T) ⊕ T) ⊕ Γ) := fun t t' h => by
    simpa using h
  have hab : ∀ t t' : T, (Sum.inl (Sum.inr t') : ((X ⊕ T) ⊕ T) ⊕ Γ) ≠
      Sum.inl (Sum.inl (Sum.inr t)) := fun t t' h => by
    simp at h
  have hA : (Sum.inl '' Set.range fun t : T => (Sum.inl (Sum.inr t) : (X ⊕ T) ⊕ T) :
      Set (((X ⊕ T) ⊕ T) ⊕ Γ)) =
      (fun t : T => (Sum.inl (Sum.inl (Sum.inr t)) : ((X ⊕ T) ⊕ T) ⊕ Γ)) ''
        ↑(Finset.univ : Finset T) := by
    rw [Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  apply ext
  rw [execute_val, val_add, val_sum, hA, mapHeads_val, mapHeads_val]
  simp only [signedWire_val]
  conv_lhs => rw [← CfgSeries.tsum_single σ.val]
  conv_rhs => rw [← CfgSeries.tsum_single σ.val]
  rw [CfgSeries.pushforward_tsum, CfgSeries.pushforward_tsum, CfgSeries.tsum_mul,
    CfgSeries.expect_tsum]
  refine tsum_congr fun K => ?_
  rw [CfgSeries.pushforward_smul, CfgSeries.pushforward_smul, CfgSeries.smul_mul',
    CfgSeries.expect_smul, CfgSeries.pushforward_single, CfgSeries.pushforward_single]
  by_cases hK : σ.val K = 0
  · rw [hK, zero_smul, zero_smul]
  congr 1
  have hK' : ∀ t ∈ (Finset.univ : Finset T), ∀ s',
      (s', (Sum.inl (Sum.inl (Sum.inr t)) : ((X ⊕ T) ⊕ T) ⊕ Γ)) ∈
        (headMap (Γ := Γ) Sum.inl K).heads → s' = s t := by
    intro t _ s' hs'
    rw [Configuration.heads_mapSymbols] at hs'
    obtain ⟨⟨s'', c⟩, hc, hq⟩ := hs'
    simp only [Prod.map, id, Prod.mk.injEq] at hq
    obtain ⟨hss, hq⟩ := hq
    subst hss
    rcases c with c | g
    · simp only [Sum.map_inl, Sum.inl.injEq] at hq
      subst hq
      exact hs t _ ⟨K, hK, hc⟩
    · simp at hq
  rw [CfgSeries.expect_single_mul_prod_exp_wire _ _ s ha hab Finset.univ _ hK'
    SortedSeries.moveCopy (fun t _ => rfl) fun c hc => ?_]
  · congr 1
    rw [Configuration.relabel_eq_mapSymbols, Configuration.mapSymbols_mapSymbols]
    exact Configuration.mapSymbols_congr (σ.sorted K hK) (fun c => by rcases c with x | t <;> rfl)
      fun _ => rfl
  · rcases c with ((x | t) | t') | g
    · rfl
    · exact absurd rfl (hc t (Finset.mem_univ t))
    · rfl
    · rfl

end SortedCfgSeries

/-! ## The instance -/

/-- **The series at 1 under the product satisfy the rules of execution**: the sorted series, with
a fixed type `Γ` of term symbols, the product as sum, the expectation as execution and the
exponentials of wires as wires, are an instance of `Contraction.Logic.ExecutionRules`
(Paper III at main 0e8f3800, Section 8, the facts (E1), (E2) and (E3) of the proof of
Theorem 8.3, LOG-127). -/
noncomputable instance SortedCfgSeries.executionRules (Γ : Type u) :
    Contraction.Logic.ExecutionRules (SortedCfgSeries Γ) where
  relabel e := SortedCfgSeries.mapHeads e
  relabel_refl σ := SortedCfgSeries.mapHeads_id σ
  relabel_trans e e' σ := SortedCfgSeries.mapHeads_comp e e' σ
  relabel_injective e := SortedCfgSeries.mapHeads_injective e.injective
  HasLiteral := SortedCfgSeries.HasLiteral
  not_hasLiteral_zero := SortedCfgSeries.not_hasLiteral_zero
  hasLiteral_add := SortedCfgSeries.hasLiteral_add
  hasLiteral_relabel e := SortedCfgSeries.hasLiteral_mapHeads e.injective
  exists_relabel e σ h := SortedCfgSeries.exists_mapHeads e.injective σ h
  wire := SortedCfgSeries.wire
  relabel_wire e a b := SortedCfgSeries.mapHeads_wire e a b
  hasLiteral_wire := SortedCfgSeries.hasLiteral_wire
  execute := SortedCfgSeries.execute
  hasLiteral_execute := SortedCfgSeries.hasLiteral_execute
  execute_empty := SortedCfgSeries.execute_empty
  execute_add_execute := SortedCfgSeries.execute_add_execute
  execute_union R S σ τ _ hσ hτ := SortedCfgSeries.execute_union R S σ τ hσ hτ
  relabel_execute e R σ := SortedCfgSeries.mapHeads_execute e.injective R σ
  execute_add_wires σ s hs := SortedCfgSeries.execute_add_wires σ s hs

end Contraction.AtOne
