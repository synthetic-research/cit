import Mathlib.Analysis.SpecificLimits.Normed
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Slots

/-!
# The weights of the parts in step (f): `D = 1`, `ω_J = 1` and `A_J = 1`

Step (f) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6 (label `proofs:thm:rec-tight`), shows that `D := W(∅; c_0)` is `1` from the
identity `∏_{J' ≠ J} A_{J'} · T(n) = 1` for every `n`, and concludes: "Hence `ω_J ≥ D = 1` for
each `J`, while `∏_J ω_J = 1`, by (c); so `ω_J = 1 = D`, and every clause `E` with the set of
leaves `J` satisfies the equations of `W(∅; c_0)`. Likewise `A_J ≤ ω_J = 1` and `∏_J A_J = 1`,
the case `n = 1`, give `A_J = 1`, and `E` satisfies those of `W({1, …, k}; d_{m'})`." This module
proves these conclusions from the half `1 ≤ Σ_hit ∏_r W(hit⁻¹(r); e_r)` of the identity, for
every `n` (`one_le_tsum_slotWeight_countPoint`, module `Slots`), without its converse: `D ≥ 1`
needs only that half, and a bound on the sum.

* **`D ≥ 1`** (`one_le_matchWeight_countPoint`): put at the leaf `j` with the sign `-` of a part
  `J` the shape with `N + P + 1` literals, `N + P` of them at `c_0`, with `P` the number of leaves
  of `F` with the sign `+`, and one literal at the other leaves with the sign `-`. For each map
  `hit`, at least `N` slots at `c_0` receive no leaf, and each weighs at most `D`
  (`slotWeight_le_matchWeight`, `slotTarget_of_free`); the other slots, at most `|F| + P` of
  them, weigh at most a bound `Ω` of the weights of the parts, finite by step (c)
  (`slotWeight_le`, `exists_partWeight_le`); and the maps number at most `(N + |F| + P)^P`. So
  `1 ≤ (N + c)^P · D^N · Ω^c` with `c = |F| + P`, for every `N`, which fails for a large `N` when
  `D < 1` (`exists_mul_pow_lt_one`, by Mathlib's `tendsto_pow_const_mul_const_pow_of_lt_one`).
  This is the paper's bound of `T(n)` by the number of maps with the factor `D^{n - 1 - k}`,
  with all the leaves of `F` with the sign `+` in place of the `k` leaves of `J`.
* **`ω_J = 1` and `D = 1`** (`partWeight_eq_one`): `1 ≤ D ≤ ω_J` for every part, and the `ω_J`
  multiply to `1` (step (c)).
* **`A_J ≥ 1`** (`one_le_matchWeight_marks_countPoint`): with one literal in every shape (the case
  `n = 1`), there is one slot at each leaf with the sign `-`, and a map `hit` with a nonzero
  product sends every leaf with the sign `+` to the slot of the leaf with the sign `-` of its part
  (steps (b) and (e)). So one map carries the sum, and its product, with the other slots at most
  `1`, is at most the weight of the slot of `J`, which is at most `A_J`.
* **The equations** (`matches_of_matchWeight_eq`): as `D = ω_J = A_J = 1` and the clauses of `u`
  have positive weights, every clause with the set of leaves `J` matches `c_0` and the marks at all
  its leaves (`partWeights_countPoint`). For uniform points, with steps (b), (c) and (e) from the
  free interpretation and `A_#^d`: `partWeights_uniform`; with the tight interpretations, for all
  marks `d`: `partWeights_tight`.
* **Counting** (`Configuration.count_out_mk`, `Configuration.count_out_prod`,
  `card_filter_getElem?_eq`, `card_slot_symbol_le_countKind`, `card_slot_le_countKind`,
  `count_le_card_slot`, `le_count_mainBlock`): an item that every renaming fixes, one without
  variables, occurs as often in every list of a configuration, and these counts add up in
  products; the main clause of the block of `j` has the literal `j⁺(c_0)` at least `k j` times,
  so as many slots, and the slots at a leaf number at most its count plus one.

Core declarations used: `Term.subst_of_vars_eq_nil` (from `Interactions.LinkEnds`),
`Item.rename` (from `Interactions.Literals`), `Sign.flip` (from `Interactions.Sign`). Package
declarations used: `Slot`, `Slot.literal`, `Slot.getElem?_literal`, `Slot.sign_literal`,
`Slot.literal_eq`, `PosLeaf`, `slotTarget`, `slotTarget_of_eq`, `slotTarget_of_hit`, `Matches`,
`SlotClause`, `slotWeight`, `mainBlock_literal`, `one_le_tsum_slotWeight_countPoint` (from
`Slots`); `countKind`, `countKind_of_neg`, `literalCount_mainBlock`,
`literalCount_kindMain_polarCount`, `negativeLeaf_uniform` (from `NegativeLeaves`); `Parts`,
`partWeight` (from `Choices`); `choices_freePoint` (from `UniformChoices`);
`Configuration.leafSet`, `leafPartition_freePoint` (from `LeafPartition`); `countAt`,
`countAt_pos_of_getElem?`, `Configuration.literalCount_eq_countAt_out`,
`Switching.exists_mem_blocks`, `Switching.leftmost` (from `LeafLinks`); `kindMain` (from
`RecordedBlockTests`); `signedShape` (from `ShapeTests`); `markShape` (from `LeafFacts`);
`Switching.wellFormed` (from `Switchings`); `shapeInterpretation`, `shapeInterpretation_mem`
(from `UniformRecords`); `uniformPoints`, `tightInterpretations`, `leafGenerators` (from
`Interpretations`); `RecAccepts` (from `AtomTests`); `Formula.points` (from `BlockTests`);
`signedOn` (from `InterfacePolars`); `Series.LiesOn`, `Configuration.out`,
`Configuration.mk_out` (from `AtOne.Series`); `Configuration.mk`, `Configuration.mk_eq_mk`,
`Configuration.mk_mul_mk`, `Configuration.mulRep`, `Configuration.one_def`, `Variant`,
`Item.rename_perm_symm` (from `ConfigurationAlgebra.Configuration`).
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Counting the occurrences of an item -/

section Counting

variable {α : Type*}

/-- **The positions of a list whose entries pass a test** number the entries that pass it. -/
theorem card_filter_getElem?_any (L : List α) (p : α → Bool) :
    ((Finset.range L.length).filter fun q => L[q]?.any p).card = L.countP p := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [List.length_cons, Finset.sum_range_succ', List.countP_cons, ← ih]
    simp

/-- **The positions of an item in a list** number its occurrences. -/
theorem card_filter_getElem?_eq [DecidableEq α] (L : List α) (x : α) :
    ((Finset.range L.length).filter fun q => L[q]? = some x).card = L.count x := by
  rw [List.count, ← card_filter_getElem?_any]
  congr 1
  refine Finset.filter_congr fun q _ => ?_
  cases L[q]? <;> simp

variable {Sym : Type u} [DecidableEq Sym]

/-- **Renaming by a permutation keeps the count of an item fixed by renamings.** -/
theorem count_map_rename_perm {x : Item Sym} (hx : ∀ f : ℕ → ℕ, x.rename f = x)
    (σ : Equiv.Perm ℕ) (L : Clause Sym) : (L.map (Item.rename σ)).count x = L.count x := by
  conv_lhs => rw [← hx σ]
  exact List.count_map_of_injective L _
    (Function.LeftInverse.injective (Item.rename_perm_symm σ)) x

/-- **Variants have the same count of an item fixed by renamings.** -/
theorem count_of_variant {x : Item Sym} (hx : ∀ f : ℕ → ℕ, x.rename f = x) {L L' : Clause Sym}
    (h : Variant L L') : L.count x = L'.count x := by
  obtain ⟨σ, hσ⟩ := h
  rw [← count_map_rename_perm hx σ L]
  exact hσ.count_eq x

namespace Configuration

/-- **The count of an item fixed by renamings** in a configuration is its count in any list of
the configuration. -/
theorem count_out_mk {x : Item Sym} (hx : ∀ f : ℕ → ℕ, x.rename f = x) (L : Clause Sym) :
    (out (mk L)).count x = L.count x :=
  count_of_variant hx (mk_eq_mk.1 (mk_out (mk L)))

/-- **The count of an item fixed by renamings adds up in a product.** -/
theorem count_out_mul {x : Item Sym} (hx : ∀ f : ℕ → ℕ, x.rename f = x)
    (C D : Configuration Sym) : (out (C * D)).count x = (out C).count x + (out D).count x := by
  rw [← mk_out C, ← mk_out D, mk_mul_mk, count_out_mk hx, mulRep, List.count_append,
    count_map_rename_perm hx, mk_out, mk_out]

/-- **The count of an item fixed by renamings adds up in a finite product.** -/
theorem count_out_prod {x : Item Sym} (hx : ∀ f : ℕ → ℕ, x.rename f = x) {ι : Type*}
    (b : Finset ι) (f : ι → Configuration Sym) :
    (out (∏ i ∈ b, f i)).count x = ∑ i ∈ b, (out (f i)).count x := by
  classical
  induction b using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, one_def, count_out_mk hx]; rfl
  | insert j b hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, count_out_mul hx, ih]

/-- A literal of a configuration is at one of its leaves. -/
theorem symbol_mem_leafSet {E : Configuration Sym} {x : Literal Sym}
    (hx : Item.literal x ∈ out E) : x.symbol ∈ E.leafSet := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hx
  show 0 < E.literalCount x.symbol
  rw [literalCount_eq_countAt_out]
  exact countAt_pos_of_getElem? hq rfl

end Configuration

end Counting

/-! ## Products and limits of weights -/

section Weights

/-- **A product of weights**, those at the indices of `T` at most `D` and all at most `Ω`. -/
theorem prod_le_pow_mul_pow {ι : Type*} [Fintype ι] (f : ι → ℝ≥0∞) (T : Finset ι)
    {D Ω : ℝ≥0∞} (hT : ∀ i ∈ T, f i ≤ D) (hΩ : ∀ i, f i ≤ Ω) :
    ∏ i, f i ≤ D ^ T.card * Ω ^ (Fintype.card ι - T.card) := by
  classical
  rw [← Finset.prod_sdiff (Finset.subset_univ T), mul_comm, ← Finset.card_univ,
    ← Finset.card_sdiff_of_subset (Finset.subset_univ T)]
  exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ hT)
    (Finset.prod_le_pow_card _ _ _ fun i _ => hΩ i)

/-- **A sum over the maps between finite types of weights at most `B`.** -/
theorem tsum_le_card_mul {α β : Type*} [Fintype α] [Fintype β]
    (f : (α → β) → ℝ≥0∞) {B : ℝ≥0∞} (h : ∀ g, f g ≤ B) :
    ∑' g, f g ≤ ((Fintype.card β ^ Fintype.card α : ℕ) : ℝ≥0∞) * B := by
  classical
  refine (tsum_le_tsum fun g => h g).trans (le_of_eq ?_)
  rw [ENNReal.tsum_const, ENat.card_eq_coe_fintype_card, Fintype.card_fun]
  simp

/-- **A polynomial times the powers of a number below `1` falls below `1`.** -/
theorem exists_mul_pow_lt_one {r K : ℝ≥0∞} (hr : r < 1) (hK : K ≠ ∞) (c P : ℕ) :
    ∃ N : ℕ, ((N + c : ℕ) : ℝ≥0∞) ^ P * r ^ N * K < 1 := by
  have hr' : r ≠ ∞ := (hr.trans ENNReal.one_lt_top).ne
  have hρ1 : r.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hr' ENNReal.one_ne_top).2 hr
    simpa using this
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one P ENNReal.toReal_nonneg hρ1).const_mul
    (((c : ℝ) + 1) ^ P * K.toReal)
  rw [mul_zero] at ht
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N, hN0, hN1⟩ : ∃ N, N₀ ≤ N ∧ 1 ≤ N := ⟨max N₀ 1, le_max_left _ _, le_max_right _ _⟩
  refine ⟨N, ?_⟩
  have hN := hN₀ N hN0
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hfin : ((N + c : ℕ) : ℝ≥0∞) ^ P * r ^ N * K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.pow_ne_top hr')) hK
  rw [← ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_one]
  refine lt_of_le_of_lt ?_ hN
  have hle : ((N + c : ℕ) : ℝ) ≤ ((c : ℝ) + 1) * N := by
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    push_cast
    nlinarith
  calc ((N + c : ℕ) : ℝ) ^ P * r.toReal ^ N * K.toReal
      ≤ (((c : ℝ) + 1) * N) ^ P * r.toReal ^ N * K.toReal := by
        gcongr
    _ = ((c : ℝ) + 1) ^ P * K.toReal * ((N : ℝ) ^ P * r.toReal ^ N) := by
        rw [mul_pow]
        ring

end Weights

namespace AtOne

variable {Sym : Type u} [DecidableEq Sym]

/-! ## The clauses that match -/

/-- **Matching depends only on the targets at the leaves of the clause.** -/
theorem Matches.congr {E : Configuration Sym} {g g' : Sym → Term Sym} (h : Matches E g)
    (hg : ∀ a ∈ E.leafSet, g a = g' a) : Matches E g' := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun x hx => (hσ x hx).trans (hg _ (Configuration.symbol_mem_leafSet hx))⟩

/-- **The weight of the clauses with the set of leaves `J` whose arguments match `g`**: `W(S; e)`
of the paper, for `g` the marks at the leaves of `S`, `c_0` at the other leaves with the sign `+`,
and `e` at the leaf with the sign `-`. -/
noncomputable def matchWeight (u : Series Sym) (J : Set Sym) (g : Sym → Term Sym) : ℝ≥0∞ :=
  ∑' E : {E : Configuration Sym // E.leafSet = J ∧ Matches E g}, u E

/-- **The clauses that match weigh at most the part.** -/
theorem matchWeight_le_partWeight (u : Series Sym) (J : Set Sym) (g : Sym → Term Sym) :
    matchWeight u J g ≤ partWeight u J :=
  tsum_comp_le_tsum_of_injective
    (f := fun E : {E : Configuration Sym // E.leafSet = J ∧ Matches E g} =>
      (⟨E.1, E.2.1⟩ : {E : Configuration Sym // E.leafSet = J}))
    (fun E E' h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h') (fun E => u E.1)

/-- **When the clauses that match weigh as much as all, every clause matches**, if the weight is
finite. -/
theorem matches_of_matchWeight_eq {u : Series Sym} {J : Set Sym} {g : Sym → Term Sym}
    (h : matchWeight u J g = partWeight u J) (hfin : partWeight u J ≠ ∞) {E : Configuration Sym}
    (hE : E.leafSet = J) (huE : u E ≠ 0) : Matches E g := by
  by_contra hm
  have h₁ := tsum_eq_add_tsum_ite (f := fun x : {E : Configuration Sym // E.leafSet = J} => u x.1)
    ⟨E, hE⟩
  have key : partWeight u J + u E ≤ partWeight u J + 0 := by
    conv_rhs => rw [add_zero]
    conv_lhs => rw [← h]
    rw [partWeight, h₁, add_comm (matchWeight u J g)]
    refine add_le_add le_rfl (le_trans (le_of_eq (tsum_congr fun x => ?_))
      (tsum_comp_le_tsum_of_injective
        (f := fun E : {E : Configuration Sym // E.leafSet = J ∧ Matches E g} =>
          (⟨E.1, E.2.1⟩ : {E : Configuration Sym // E.leafSet = J})) (fun x x' e => by
            have e' := congrArg Subtype.val e
            exact Subtype.ext e') _))
    refine (ite_eq_right fun e => hm ?_).symm
    have e' : x.1 = E := congrArg Subtype.val e
    rw [← e']
    exact x.2.2
  exact huE (le_antisymm ((ENNReal.add_le_add_iff_left hfin).1 key) zero_le)

/-- **The weights of the parts are finite and bounded**, when they multiply to `1` (step (c)). -/
theorem exists_partWeight_le {u : Series Sym}
    (hprod : Finite (Parts u) ∧ ∏ᶠ K : Parts u, partWeight u K.1 = 1) :
    ∃ Ω : ℝ≥0∞, Ω ≠ ∞ ∧ 1 ≤ Ω ∧
      ∀ E, u E ≠ 0 → E.leafSet.Nonempty → partWeight u E.leafSet ≤ Ω := by
  obtain ⟨hfin, hp⟩ := hprod
  let _ := Fintype.ofFinite (Parts u)
  rw [finprod_eq_prod_of_fintype] at hp
  have hne : ∀ K : Parts u, partWeight u K.1 ≠ ∞ := fun K => by
    have h0 : ∏ K' ∈ Finset.univ.erase K, partWeight u K'.1 ≠ 0 := by
      intro h0
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ K), h0, mul_zero] at hp
      exact zero_ne_one hp
    intro htop
    have h1 := Finset.mul_prod_erase Finset.univ (fun K : Parts u => partWeight u K.1)
      (Finset.mem_univ K)
    rw [hp, htop, ENNReal.top_mul h0] at h1
    exact ENNReal.top_ne_one h1
  refine ⟨1 + ∑ K : Parts u, partWeight u K.1,
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun K _ => hne K⟩,
    le_self_add, fun E hE hne' => le_trans ?_ le_add_self⟩
  exact Finset.single_le_sum (f := fun K : Parts u => partWeight u K.1) (fun _ _ => zero_le)
    (Finset.mem_univ ⟨E.leafSet, E, hE, rfl, hne'⟩)

/-- **Weights of the parts at least `1` that multiply to `1` are `1`.** -/
theorem partWeight_eq_one {u : Series Sym}
    (hprod : Finite (Parts u) ∧ ∏ᶠ K : Parts u, partWeight u K.1 = 1)
    (h : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → 1 ≤ partWeight u E.leafSet) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty → partWeight u E.leafSet = 1 := by
  obtain ⟨hfin, hp⟩ := hprod
  let _ := Fintype.ofFinite (Parts u)
  rw [finprod_eq_prod_of_fintype] at hp
  intro E hE hne
  refine le_antisymm ?_ (h E hE hne)
  rw [← hp]
  refine Finset.single_le_prod (f := fun K : Parts u => partWeight u K.1) (fun K _ => ?_)
    (Finset.mem_univ ⟨E.leafSet, E, hE, rfl, hne⟩)
  obtain ⟨E', hE', hK, hne''⟩ := K.2
  rw [← hK]
  exact h E' hE' (hK ▸ hne'')

/-! ## Leaves shared by clauses -/

section Parts

variable {u : Series Sym}

/-- **Two clauses of a partition that share a leaf have the same leaves.** -/
theorem leafSet_eq_of_mem
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    {E E' : Configuration Sym} (hE : u E ≠ 0) (hE' : u E' ≠ 0) {a : Sym} (ha : a ∈ E.leafSet)
    (ha' : a ∈ E'.leafSet) : E.leafSet = E'.leafSet :=
  (hpart E E' hE hE').resolve_right fun hd => Set.disjoint_left.1 hd ha ha'

end Parts

/-! ## Counting slots -/

section SlotCounts

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {F : Formula Sym} {w : Switching F}

/-- **Two slots at one leaf are in one block**, as the blocks are disjoint. -/
theorem Slot.block_eq (hF : F.DistinctLeaves) {r r' : Slot s κ w.blocks}
    (h : r.literal.symbol = r'.literal.symbol) : r.1.1 = r'.1.1 := by
  by_contra hne
  have h₁ := (mainBlock_literal r.getElem?_literal).1
  have h₂ := (mainBlock_literal r'.getElem?_literal).1
  rw [h] at h₁
  exact Finset.disjoint_left.1 ((w.wellFormed hF).disjoint _ r.1.1.2 _ r'.1.1.2
    fun e => hne (Subtype.ext e)) h₁ h₂

/-- **The slots at a leaf** number at most the literals at that leaf of the main clause of their
block. -/
theorem card_slot_symbol_le (hF : F.DistinctLeaves) (r₀ : Slot s κ w.blocks) :
    (Finset.univ.filter fun r : Slot s κ w.blocks => r.literal.symbol = r₀.literal.symbol).card ≤
      countAt r₀.literal.symbol (Configuration.out (∏ i ∈ r₀.1.1.1, kindMain s κ i)) := by
  rw [countAt, ← card_filter_getElem?_any]
  refine Finset.card_le_card_of_injOn (fun r => r.1.2) (fun r hr => ?_) (fun r hr r' hr' e => ?_)
  · have hr₁ := (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).2
    have hq := r.getElem?_literal
    rw [congrArg Subtype.val (Slot.block_eq hF hr₁)] at hq
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2
      (List.getElem?_eq_some_iff.1 hq).1, ?_⟩)
    rw [hq]
    simp [hr₁]
  · have hr₁ := (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).2
    have hr₂ := (Finset.mem_filter.1 (Finset.mem_coe.1 hr')).2
    exact Subtype.ext (Prod.ext (Slot.block_eq hF (hr₁.trans hr₂.symm)) e)

/-- **The slots whose literal is `x`** number at least the occurrences of `x` in the main clause
of a block, when `x` is at a leaf with the sign `-`. -/
theorem count_le_card_slot {b : Finset Sym} (hb : b ∈ w.blocks) {x : Literal Sym}
    (hs : s x.symbol = .neg) :
    (Configuration.out (∏ i ∈ b, kindMain s κ i)).count (.literal x) ≤
      (Finset.univ.filter fun r : Slot s κ w.blocks => r.literal = x).card := by
  rw [← card_filter_getElem?_eq]
  refine Finset.card_le_card_of_surjOn (fun r => r.1.2) fun q hq => ?_
  have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
  exact ⟨⟨(⟨b, hb⟩, q), x, hq', hs⟩, Finset.mem_coe.2 (Finset.mem_filter.2
    ⟨Finset.mem_univ _, (Slot.literal_eq _ hq').symm⟩), rfl⟩

variable {Atom : Type v} {d : Atom → Term Sym} {atom : Sym → Atom} {n : Sym} {k : Sym → ℕ}

/-- **At a leaf, the slots for the counts `k` number at most `k + 1`.** -/
theorem card_slot_symbol_le_countKind (hF : F.DistinctLeaves) (a : Sym) :
    (Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
      r.literal.symbol = a).card ≤ k a + 1 := by
  by_cases h : ∃ r₀ : Slot s (countKind s d atom n k) w.blocks, r₀.literal.symbol = a
  · obtain ⟨r₀, rfl⟩ := h
    refine (card_slot_symbol_le hF r₀).trans (le_of_eq ?_)
    rw [← Configuration.literalCount_eq_countAt_out,
      literalCount_mainBlock (mainBlock_literal r₀.getElem?_literal).1,
      literalCount_kindMain_polarCount (countKind_of_neg r₀.sign_literal)]
  · push Not at h
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun r _ => h r)]
    exact Nat.zero_le _

/-- **The slots for the counts `k`** number at most `Σ_a (k a + 1)` over the leaves. -/
theorem card_slot_le_countKind (hF : F.DistinctLeaves) :
    Fintype.card (Slot s (countKind s d atom n k) w.blocks) ≤ ∑ a ∈ F.leaves, (k a + 1) := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := fun r : Slot s (countKind s d atom n k) w.blocks => r.literal.symbol) (t := F.leaves)
    fun r _ => Finset.mem_coe.2 ((w.wellFormed hF).subset _ r.1.1.2
      (mainBlock_literal r.getElem?_literal).1)]
  exact Finset.sum_le_sum fun a _ => card_slot_symbol_le_countKind hF a

/-- **The main clause of a block with a leaf `j` with the sign `-` has the literal `j⁺(c_0)` at
least `k j` times, and the literal `j⁺(d)` of the mark at least once.** -/
theorem le_count_mainBlock (hd : ∀ α, (d α).vars = []) {b : Finset Sym} {j : Sym} (hj : j ∈ b)
    (hs : s j = .neg) :
    k j ≤ (Configuration.out (∏ i ∈ b, kindMain s (countKind s d atom n k) i)).count
      (.literal ⟨.pos, j, .symbol n⟩) ∧
    1 ≤ (Configuration.out (∏ i ∈ b, kindMain s (countKind s d atom n k) i)).count
      (.literal ⟨.pos, j, d (atom j)⟩) := by
  have hg₀ : ∀ f : ℕ → ℕ, (Item.literal ⟨.pos, j, .symbol n⟩ : Item Sym).rename f =
      .literal ⟨.pos, j, .symbol n⟩ := fun _ => rfl
  have hg₁ : ∀ f : ℕ → ℕ, (Item.literal ⟨.pos, j, d (atom j)⟩ : Item Sym).rename f =
      .literal ⟨.pos, j, d (atom j)⟩ := fun f => by
    show Item.literal ⟨.pos, j, (d (atom j)).subst _⟩ = _
    rw [Term.subst_of_vars_eq_nil (hd _)]
  have hmain : kindMain s (countKind s d atom n k) j = Configuration.mk
      (.literal ⟨.pos, j, d (atom j)⟩ :: List.replicate (k j) (.literal ⟨.pos, j, .symbol n⟩)) := by
    unfold kindMain
    rw [countKind_of_neg hs]
    simp [signedShape, markShape, hs, Sign.flip, List.map_replicate]
  rw [Configuration.count_out_prod hg₀, Configuration.count_out_prod hg₁]
  constructor
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
    rw [hmain, Configuration.count_out_mk hg₀, List.count_cons, List.count_replicate_self]
    exact Nat.le_add_right _ _
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
    rw [hmain, Configuration.count_out_mk hg₁, List.count_cons_self]
    exact Nat.le_add_left _ _

end SlotCounts

/-! ## Bounds on the slot weights -/

section SlotWeights

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {F : Formula Sym} {w : Switching F}
  {u : Series Sym} {mark : Sym → Term Sym} {n : Sym} {L : Finset Sym}
  {hit : PosLeaf s L → Slot s κ w.blocks} {r : Slot s κ w.blocks}

/-- **A slot of nonzero weight has a clause.** -/
theorem exists_slotClause_of_ne_zero (h : slotWeight u mark n hit r ≠ 0) :
    ∃ E, SlotClause u mark n hit r E := by
  by_contra hE
  push Not at hE
  exact h (tsum_eq_zero_iff.2 fun E => absurd E.2 (hE E.1))

/-- **A slot weighs at most a bound on the weights of the parts**, in a partition. -/
theorem slotWeight_le
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    {B : ℝ≥0∞} (hB : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → partWeight u E.leafSet ≤ B) :
    slotWeight u mark n hit r ≤ B := by
  by_cases h : ∃ E, SlotClause u mark n hit r E
  · obtain ⟨E₁, hE₁⟩ := h
    refine le_trans ?_ (hB E₁ hE₁.1 ⟨_, hE₁.2.1⟩)
    have hf : ∀ E : {E : Configuration Sym // SlotClause u mark n hit r E},
        E.1.leafSet = E₁.leafSet := fun E =>
      leafSet_eq_of_mem hpart E.2.1 hE₁.1 E.2.2.1 hE₁.2.1
    exact tsum_comp_le_tsum_of_injective
      (f := fun E => (⟨E.1, hf E⟩ : {E : Configuration Sym // E.leafSet = E₁.leafSet}))
      (fun E E' e => by
        have e' := congrArg Subtype.val e
        exact Subtype.ext e') (fun E => u E.1)
  · have : IsEmpty {E : Configuration Sym // SlotClause u mark n hit r E} :=
      ⟨fun E => h ⟨E.1, E.2⟩⟩
    rw [slotWeight, tsum_empty]
    exact zero_le

/-- **A slot weighs at most the clauses of a part that match `g`**, when its clauses are in the
part and its targets are `g` at their leaves. -/
theorem slotWeight_le_matchWeight {J : Set Sym} {g : Sym → Term Sym}
    (hJ : ∀ E, u E ≠ 0 → r.literal.symbol ∈ E.leafSet → E.leafSet = J)
    (hg : ∀ E, SlotClause u mark n hit r E → ∀ a ∈ E.leafSet, slotTarget mark n hit r a = g a) :
    slotWeight u mark n hit r ≤ matchWeight u J g :=
  tsum_comp_le_tsum_of_injective
    (f := fun E : {E : Configuration Sym // SlotClause u mark n hit r E} =>
      (⟨E.1, hJ E.1 E.2.1 E.2.2.1, E.2.2.2.2.congr (hg E.1 E.2)⟩ :
        {E : Configuration Sym // E.leafSet = J ∧ Matches E g}))
    (fun E E' e => by
      have e' := congrArg Subtype.val e
      exact Subtype.ext e') (fun E => u E.1)

/-- **The targets of a slot at `c_0` that no leaf is sent to** are all `c_0`. -/
theorem slotTarget_of_free (harg : r.literal.arg = .symbol n) (hfree : ∀ a, hit a ≠ r) (a : Sym) :
    slotTarget mark n hit r a = .symbol n := by
  unfold slotTarget
  split_ifs with h₁ h₂ h₃
  · exact harg
  · exact absurd h₃ (hfree _)
  · rfl
  · rfl

end SlotWeights

/-! ## Step (f) at the record focus -/

section RecordFocus

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {o : Sym}

/-- **`D ≥ 1`** for each part: for a point `u` of the type of `F` in `A_#^d`, with steps (b),
(c) and (e), the clauses of the part of a clause `E₀` whose arguments all match `c_0` weigh at
least `1`. The shape at the leaf `j` with the sign `-` of the part has `N + 1` literals, `N` of
them at `c_0`; a slot at `c_0` that no leaf is sent to weighs at most `D`, and the other slots,
at most `Ω` each, are boundedly many; so `1 ≤ (N + c)^P D^N Ω^C` for every `N`, which fails for
large `N` when `D < 1`. -/
theorem one_le_matchWeight_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) (atom : Sym → Atom)
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hneg : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∃ a ∈ E.leafSet, s a = .neg ∧
      ∀ b ∈ E.leafSet, s b = .neg → b = a)
    {Ω : ℝ≥0∞} (hΩ : Ω ≠ ∞) (hΩ1 : 1 ≤ Ω)
    (hω : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → partWeight u E.leafSet ≤ Ω)
    {E₀ : Configuration Sym} (hE₀ : u E₀ ≠ 0) (hne : E₀.leafSet.Nonempty) :
    1 ≤ matchWeight u E₀.leafSet (fun _ => .symbol n) := by
  classical
  obtain ⟨j, hj, hsj, -⟩ := hneg E₀ hE₀ hne
  have hjF : j ∈ F.leaves := hsub E₀ hE₀ hj
  let _ := Fintype.ofFinite (PosLeaf s F.leaves)
  by_contra hD
  push Not at hD
  obtain ⟨N, hN⟩ := exists_mul_pow_lt_one hD (ENNReal.pow_ne_top hΩ
    (n := F.leaves.card + Fintype.card (PosLeaf s F.leaves)))
    (F.leaves.card + Fintype.card (PosLeaf s F.leaves)) (Fintype.card (PosLeaf s F.leaves))
  let k : Sym → ℕ := fun a => if a = j then N + Fintype.card (PosLeaf s F.leaves) else 0
  let w := Switching.leftmost F
  have h1 := one_le_tsum_slotWeight_countPoint hn s hF hd atom k hu hlies hone hneg w
  refine absurd (h1.trans ?_) (not_le.2 hN)
  obtain ⟨b, hb, hjb⟩ := Switching.exists_mem_blocks w hjF
  have hkj : k j = N + Fintype.card (PosLeaf s F.leaves) := ite_eq_left rfl
  have hx₀ : N + Fintype.card (PosLeaf s F.leaves) ≤
      (Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
        r.literal = ⟨.pos, j, .symbol n⟩).card := by
    rw [← hkj]
    exact (le_count_mainBlock (s := s) (atom := atom) (n := n) (k := k) (fun α => (hd α).1) hjb
      hsj).1.trans (count_le_card_slot hb hsj)
  have hslots : Fintype.card (Slot s (countKind s d atom n k) w.blocks) ≤
      N + (F.leaves.card + Fintype.card (PosLeaf s F.leaves)) := by
    refine (card_slot_le_countKind hF).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' F.leaves j, ite_eq_left hjF, Finset.sum_const,
      smul_eq_mul, mul_one]
    omega
  have hbound : ∀ hit : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks,
      ∏ r, slotWeight u (fun a => d (atom a)) n hit r ≤
        matchWeight u E₀.leafSet (fun _ => .symbol n) ^ N *
          Ω ^ (F.leaves.card + Fintype.card (PosLeaf s F.leaves)) := by
    intro hit
    let T := Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
      r.literal = ⟨.pos, j, .symbol n⟩ ∧ ∀ a, hit a ≠ r
    have hT : N ≤ T.card := by
      have h₁ := Finset.le_card_sdiff (Finset.univ.image hit)
        (Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
          r.literal = ⟨.pos, j, .symbol n⟩)
      have h₂ : (Finset.univ.image hit).card ≤ Fintype.card (PosLeaf s F.leaves) :=
        Finset.card_image_le.trans (le_of_eq Finset.card_univ)
      have h₃ : (Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
          r.literal = ⟨.pos, j, .symbol n⟩) \ Finset.univ.image hit ⊆ T := by
        intro r hr
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, not_exists] at hr
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr.1, fun a ha => hr.2 a ha⟩
      have h₄ := Finset.card_le_card h₃
      omega
    refine (prod_le_pow_mul_pow _ T (fun r hr => ?_) fun r => slotWeight_le hpart hω).trans
      (mul_le_mul' (pow_le_pow_right_of_le_one hD.le hT) (pow_le_pow_right hΩ1 (by omega)))
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hrj : r.literal.symbol = j := by rw [hr.1]
    have harg : r.literal.arg = .symbol n := by rw [hr.1]
    exact slotWeight_le_matchWeight (fun E hE hjE => leafSet_eq_of_mem hpart hE hE₀ (hrj ▸ hjE) hj)
      fun E _ a _ => slotTarget_of_free harg hr.2 a
  refine (tsum_le_card_mul _ hbound).trans ?_
  rw [← mul_assoc, Nat.cast_pow]
  exact mul_le_mul_left (mul_le_mul_left
    (pow_le_pow_left₀ zero_le (by exact_mod_cast hslots) _) _) _

/-- **`A_J ≥ 1`** for each part, once the parts weigh at most `1`: for a point `u` of the type of
`F` in `A_#^d`, with steps (b) and (e), the clauses of the part of a clause `E₀` whose arguments
all match the marks weigh at least `1`. With one literal in each shape (`n = 1`), there is one
slot at each leaf with the sign `-`, and a map `hit` with a nonzero product sends each leaf with
the sign `+` to the slot at the leaf with the sign `-` of its part; so one map carries the sum,
and its product is at most the weight of the slot of the part. -/
theorem one_le_matchWeight_marks_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) (atom : Sym → Atom)
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hneg : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∃ a ∈ E.leafSet, s a = .neg ∧
      ∀ b ∈ E.leafSet, s b = .neg → b = a)
    (hω : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → partWeight u E.leafSet ≤ 1)
    {E₀ : Configuration Sym} (hE₀ : u E₀ ≠ 0) (hne : E₀.leafSet.Nonempty) :
    1 ≤ matchWeight u E₀.leafSet (fun a => d (atom a)) := by
  classical
  obtain ⟨j, hj, hsj, -⟩ := hneg E₀ hE₀ hne
  have hjF : j ∈ F.leaves := hsub E₀ hE₀ hj
  let k : Sym → ℕ := fun _ => 0
  let w := Switching.leftmost F
  have h1 := one_le_tsum_slotWeight_countPoint hn s hF hd atom k hu hlies hone hneg w
  -- one slot at each leaf
  have huniq : ∀ r r' : Slot s (countKind s d atom n k) w.blocks,
      r.literal.symbol = r'.literal.symbol → r = r' := by
    intro r r' h
    have hc : (Finset.univ.filter fun r'' : Slot s (countKind s d atom n k) w.blocks =>
        r''.literal.symbol = r.literal.symbol).card ≤ 1 :=
      card_slot_symbol_le_countKind (k := k) hF r.literal.symbol
    exact Finset.card_le_one.1 hc r (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) r'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩)
  -- clauses that share a leaf share their leaf with the sign `-`
  have hsame : ∀ E E', u E ≠ 0 → u E' ≠ 0 → ∀ a ∈ E.leafSet, a ∈ E'.leafSet →
      ∀ b ∈ E.leafSet, s b = .neg → ∀ b' ∈ E'.leafSet, s b' = .neg → b = b' := by
    intro E E' hE hE' a ha ha' b hb hsb b' hb' hsb'
    have hEE' := leafSet_eq_of_mem hpart hE hE' ha ha'
    obtain ⟨c, -, -, hc⟩ := hneg E hE ⟨a, ha⟩
    exact (hc b hb hsb).trans (hc b' (hEE' ▸ hb') hsb').symm
  -- a map with a nonzero product sends each leaf to the leaf with the sign `-` of its part
  have hsupp : ∀ hit : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks,
      ∏ r, slotWeight u (fun a => d (atom a)) n hit r ≠ 0 → ∀ (α : PosLeaf s F.leaves) E,
        u E ≠ 0 → α.1 ∈ E.leafSet → ∀ b ∈ E.leafSet, s b = .neg →
          (hit α).literal.symbol = b := by
    intro hit hprod α E hE hα b hb hsb
    obtain ⟨E', hE'⟩ := exists_slotClause_of_ne_zero
      (Finset.prod_ne_zero_iff.1 hprod (hit α) (Finset.mem_univ _))
    exact hsame E' E hE'.1 hE α.1 (hE'.2.2.1 α rfl) hα _ hE'.2.1 (hit α).sign_literal b hb hsb
  -- so two maps with nonzero products are equal
  have hunique : ∀ h h' : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks,
      ∏ r, slotWeight u (fun a => d (atom a)) n h r ≠ 0 →
      ∏ r, slotWeight u (fun a => d (atom a)) n h' r ≠ 0 → h = h' := by
    intro h h' hh hh'
    funext α
    obtain ⟨E, hE⟩ := exists_slotClause_of_ne_zero
      (Finset.prod_ne_zero_iff.1 hh (h α) (Finset.mem_univ _))
    exact huniq _ _ ((hsupp h hh α E hE.1 (hE.2.2.1 α rfl) _ hE.2.1 (h α).sign_literal).trans
      (hsupp h' hh' α E hE.1 (hE.2.2.1 α rfl) _ hE.2.1 (h α).sign_literal).symm)
  -- and one map carries the sum
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, 1 ≤ ∏ r, slotWeight u (fun a => d (atom a)) n h₀ r := by
    by_cases hz : ∃ h₀ : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks,
        ∏ r, slotWeight u (fun a => d (atom a)) n h₀ r ≠ 0
    · obtain ⟨h₀, hz⟩ := hz
      refine ⟨h₀, ?_⟩
      rwa [tsum_eq_single h₀ fun h' hne' => by
        by_contra hne''
        exact hne' (hunique h' h₀ hne'' hz)] at h1
    · push Not at hz
      rw [tsum_eq_zero_iff.2 hz] at h1
      exact absurd h1 (by simp)
  have hh₀' : ∏ r, slotWeight u (fun a => d (atom a)) n h₀ r ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one hh₀).ne'
  -- the slot of `j`
  obtain ⟨b, hb, hjb⟩ := Switching.exists_mem_blocks w hjF
  obtain ⟨rj, hrj⟩ : ∃ r : Slot s (countKind s d atom n k) w.blocks,
      r.literal = ⟨.pos, j, d (atom j)⟩ := by
    have := (le_count_mainBlock (s := s) (atom := atom) (n := n) (k := k) (fun α => (hd α).1) hjb
      hsj).2.trans (count_le_card_slot hb (x := ⟨.pos, j, d (atom j)⟩) hsj)
    obtain ⟨r, hr⟩ := Finset.card_pos.1 this
    exact ⟨r, (Finset.mem_filter.1 hr).2⟩
  have hrjs : rj.literal.symbol = j := by rw [hrj]
  -- the product is at most the weight of the slot of `j`
  have hle : ∏ r, slotWeight u (fun a => d (atom a)) n h₀ r ≤
      slotWeight u (fun a => d (atom a)) n h₀ rj := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ rj)]
    exact mul_le_of_le_one_right' (Finset.prod_le_one fun r _ => slotWeight_le hpart hω)
  refine hh₀.trans (hle.trans (slotWeight_le_matchWeight
    (fun E hE hjE => leafSet_eq_of_mem hpart hE hE₀ (hrjs ▸ hjE) hj) fun E hEc a ha => ?_))
  have hjE : j ∈ E.leafSet := hrjs ▸ hEc.2.1
  cases hsa : s a with
  | pos =>
    have haF : a ∈ F.leaves := hsub E hEc.1 ha
    exact slotTarget_of_hit ⟨haF, hsa⟩ (huniq _ _ ((hsupp h₀ hh₀' ⟨a, haF, hsa⟩ E hEc.1 ha j hjE
      hsj).trans hrjs.symm))
  | neg =>
    obtain ⟨c, -, -, hc⟩ := hneg E hEc.1 ⟨a, ha⟩
    have haj : a = j := (hc a ha hsa).trans (hc j hjE hsj).symm
    rw [slotTarget_of_eq (haj.trans hrjs.symm), hrj, haj]

/-- **Step (f) at the record focus: the weights of the parts are `1`**, from the forward
inequality alone. For a point `u` of the type of `F` in `A_#^d`, with the marks `d`, terms without
variables different from `c_0 = n`, with steps (b), (c) and (e): every part `J` has `ω_J = 1`,
`D = W(∅; c_0) = 1` and `A_J = W({1, …, k}; d_{m'}) = 1`, and every clause with the set of leaves
`J` satisfies the equations of both: its arguments match `c_0` at all its leaves, and the marks
at all its leaves. -/
theorem partWeights_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) (atom : Sym → Atom)
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hprod : Finite (Parts u) ∧ ∏ᶠ K : Parts u, partWeight u K.1 = 1)
    (hneg : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∃ a ∈ E.leafSet, s a = .neg ∧
      ∀ b ∈ E.leafSet, s b = .neg → b = a) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      partWeight u E.leafSet = 1 ∧ matchWeight u E.leafSet (fun _ => .symbol n) = 1 ∧
        matchWeight u E.leafSet (fun a => d (atom a)) = 1 ∧
        Matches E (fun _ => .symbol n) ∧ Matches E (fun a => d (atom a)) := by
  obtain ⟨Ω, hΩ, hΩ1, hω⟩ := exists_partWeight_le hprod
  have hD : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → 1 ≤ matchWeight u E.leafSet (fun _ => .symbol n) :=
    fun E hE hne => one_le_matchWeight_countPoint hn s hF hd atom hu hlies hone hsub hpart hneg hΩ
      hΩ1 hω hE hne
  have hω1 := partWeight_eq_one hprod fun E hE hne =>
    (hD E hE hne).trans (matchWeight_le_partWeight _ _ _)
  intro E hE hne
  have hωE := hω1 E hE hne
  have hfin : partWeight u E.leafSet ≠ ∞ := by
    rw [hωE]
    exact ENNReal.one_ne_top
  have hD' : matchWeight u E.leafSet (fun _ => .symbol n) = 1 :=
    le_antisymm ((matchWeight_le_partWeight _ _ _).trans hωE.le) (hD E hE hne)
  have hA' : matchWeight u E.leafSet (fun a => d (atom a)) = 1 :=
    le_antisymm ((matchWeight_le_partWeight _ _ _).trans hωE.le)
      (one_le_matchWeight_marks_countPoint hn s hF hd atom hu hlies hone hsub hpart hneg
        (fun E' hE' hne' => (hω1 E' hE' hne').le) hE hne)
  exact ⟨hωE, hD', hA', matches_of_matchWeight_eq (hD'.trans hωE.symm) hfin rfl hE,
    matches_of_matchWeight_eq (hA'.trans hωE.symm) hfin rfl hE⟩

/-- **Step (f) for uniform points: the weights of the parts are `1`** (the theorem "Tight types at
F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6). For a uniform point `u` of `F`
for a class of interpretations that contains the free interpretation and `A_#^d`: every part has
`ω_J = 1`, `W(∅; c_0) = 1` and `W({1, …, k}; d_{m'}) = 1`, and every clause of `u` with literals
satisfies the equations of both. -/
theorem partWeights_uniform {Cl : Set (Interpretation Atom Sym)} {atom : Sym → Atom} (y : ℕ)
    (hfree : shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}) ∈ Cl)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n)
    (hcount : shapeInterpretation m o (fun _ => .pos)
      (fun α => Set.range (markShape (d α) (.symbol n))) ∈ Cl)
    (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      partWeight u E.leafSet = 1 ∧ matchWeight u E.leafSet (fun _ => .symbol n) = 1 ∧
        matchWeight u E.leafSet (fun a => d (atom a)) = 1 ∧
        Matches E (fun _ => .symbol n) ∧ Matches E (fun a => d (atom a)) := by
  have hfreePts := hu.2 _ hfree
  obtain ⟨hb₁, hb₂, hb₃, -⟩ := leafPartition_freePoint y hn s hF hfreePts
  exact partWeights_countPoint hn s hF hd atom (hu.2 _ hcount) hu.1 hb₁ hb₂ hb₃
    (choices_freePoint y hn s hF hfreePts).1 (negativeLeaf_uniform y hfree hd hcount hn s hF hu)

/-- **Step (f) for the uniform points of the theorem "Tight types at F_rec"** (LOG-154), being
placed in Paper III (Logic) Section 5.6, with the tight interpretations: for all marks `d`, terms
without variables different from `c_0 = n`, every part has `ω_J = 1`, `W(∅; c_0) = 1` and
`W({1, …, k}; d_{m'}) = 1`, and every clause of `u` with literals matches `c_0` and the marks at
all its leaves. -/
theorem partWeights_tight {atom : Sym → Atom} (hn : n ≠ m) (s : Sym → Sign)
    (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      partWeight u E.leafSet = 1 ∧ matchWeight u E.leafSet (fun _ => .symbol n) = 1 ∧
        matchWeight u E.leafSet (fun a => d (atom a)) = 1 ∧
        Matches E (fun _ => .symbol n) ∧ Matches E (fun a => d (atom a)) :=
  partWeights_uniform 0 (shapeInterpretation_mem m o _ _) hd (shapeInterpretation_mem m o _ _) hn
    s hF hu

end RecordFocus

end AtOne

end Contraction
