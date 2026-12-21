import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.SlotInteractions

/-!
# Wires and half wires: the case analysis of step (f)

Step (f) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6 (label `proofs:thm:rec-tight`), states: "Every clause of `u` with literals is
a wire, between a leaf `α` and a leaf `α*` of one atom, or a *half wire* `[a_j^-(s)] P` at a leaf
`α*`, times record-free plain terms; and the clauses with a given set of leaves `J` have the
total weight `ω_J = 1`." After `D = ω_J = A_J = 1` (module `PartWeights`), its proof ends with
the case analysis: "If `s` is not a variable, it unifies with the symbol `c_0`, so `s = c_0`,
which does not unify with the pair `d_{m'}`. If `s` is a variable other than the `z_l` and
`k ≥ 1`, then `E` satisfies the equations of `W(∅; d_{m'})` and of `W({1, …, k}; c_0)`, so
`γ_1 ≥ W(∅; d_{m'}) W({1, …, k}; c_0) > 0`. If `s = z_l` and `k ≥ 2`, then `d_{m_l} = d_{m'}`,
so `m_l = m'`, and `E` satisfies the equations of `W({l}; d_{m'})` and of
`W({1, …, k} ∖ {l}; c_0)`, so again `γ_1 > 0`. So either `k = 1` and `s = z_1`, with
`m_1 = m'`, and `E` is a wire of one atom, or `k = 0` and `E` is a half wire." This module proves
the case analysis, and with it step (f) in full for uniform points.

It needs only the shape with two literals at `j`: the identity `∏_{J' ≠ J} A_{J'} · T(n) = 1` at
`n = 2`, in the form `Σ_hit ∏_r W(hit⁻¹(r); e_r) = 1` (`tsum_slotWeight_countPoint`, module
`SlotInteractions`), where `T(2) = D A_J + γ_1`. The regrouping of `T(n)` for all `n` is not
used.

* **The slots for one more literal at `j`** (`exists_slot_mark`, `exists_slot_zero`,
  `slot_eq_of_count_eq_zero`, `slot_eq_or_eq_of_count_eq_one`, `Slot.symbol_mem_leaves`): with
  the counts `1` at `j` and `0` elsewhere, a slot is the slot of the mark of its leaf or the slot
  `r₂` at `c_0` at `j`, and there is one slot of a mark at each leaf with the sign `-`.
* **Slots weigh at least the clauses that match** (`matchWeight_le_slotWeight`, `le_slotWeight`,
  `slotWeight_ne_zero`), when every clause of the part that matches is a clause for the slot.
* **The case analysis** (`positiveArgs_countPoint`): if the argument at `j` of a clause `E` is a
  variable `y`, its arguments at the leaves with the sign `+` are `y`. Otherwise two maps add up
  to more than `1`: `hit₁` sends every leaf with the sign `+` to the slot of the mark of the leaf
  with the sign `-` of its part, and its product is at least `1`, since `A_J = 1` for every part
  and `D = 1` for `r₂`; `hit₂` sends the leaves of `E` whose argument is not `y` to `r₂` instead,
  a term of `γ_1`, and its product is positive, since `E` is a clause for both slots at `j`, with
  `y ↦ d_{m'}` and the other variables to `c_0` at the slot of the mark, and `y ↦ c_0` and the
  other variables to their marks at `r₂` (`le_slotWeight`). Both of the paper's cases are of
  this form: in the first, all leaves with the sign `+` of `E` go to `r₂`; in the second, all but
  `i_l`, and `d_{m_l} = d_{m'}` as `E` matches the marks.
* **Wires** (`IsWire`, `IsHalfWire`, `exists_var_of_subst`, `Literal.eq_mk`,
  `Configuration.literal_eq_of_literalCount_eq_one`, `wires_countPoint`): the argument at `j` is
  a variable, as it matches `c_0` and the mark of `j`, which differs from `c_0`; the pair form of
  the marks is not needed. With different variables at the leaves with the sign `+` (step (d)), a
  clause with literals is a half wire, or a wire between two leaves with the same mark.
* **Uniform points** (`wires_uniform`, `wires_tight`): with steps (b) to (e) from the free
  interpretation and `A_#^d`, and marks that tell the atoms of the leaves apart (`numeral`,
  `exists_marks_injOn`, `IsWire.of_comp`), step (f) in full: every clause of `u` with literals is
  a wire of one atom or a half wire, times record-free plain terms (step (c)), and the clauses
  with its set of leaves weigh `ω_J = 1` (`partWeights_uniform`).

The partition of step (b) enters the case analysis twice: through `tsum_slotWeight_countPoint`,
whose converse needs it for connectedness, and in `hit₁`, which is well defined, and has the
bounds above, because a leaf with the sign `+` lies in one part, with one leaf with the sign `-`
(step (e)). For uniform points it comes from step (b) in the free interpretation
(`leafPartition_freePoint`), with the other hypotheses.

Core declarations used: `Term.subst`, `Term.subst_var` (from `Terms.Term`); `Term.vars` (from
`Interactions.Renaming`). Package declarations used: `Slot`, `Slot.literal`,
`Slot.getElem?_literal`, `Slot.sign_literal`, `PosLeaf`, `SlotClause`, `slotWeight`,
`slotTarget_of_eq`, `slotTarget_of_hit`, `slotTarget_of_ne`, `Matches`, `mainBlock_literal` (from
`Slots`); `tsum_slotWeight_countPoint` (from `SlotInteractions`); `Matches.congr`, `matchWeight`,
`Configuration.symbol_mem_leafSet`, `leafSet_eq_of_mem`, `le_count_mainBlock`, `count_le_card_slot`,
`card_slot_symbol_le_countKind`, `slotTarget_of_free`, `partWeights_countPoint`,
`partWeights_uniform` (from `PartWeights`); `countAt`, `eq_of_countAt_le_one`,
`exists_getElem?_of_countAt_pos`, `Configuration.literalCount`,
`Configuration.literalCount_eq_countAt_out`, `Configuration.head_mem_heads`,
`Switching.exists_mem_blocks`, `Switching.leftmost` (from `LeafLinks`); `Formula.leaves`,
`Formula.DistinctLeaves`, `Switching.blocks`, `Switching.wellFormed` (from `Switchings`);
`Configuration.leafSet`, `leafPartition_freePoint` (from `LeafPartition`); `countKind`,
`negativeLeaf_uniform` (from `NegativeLeaves`); `leafArguments_free` (from `LeafArguments`);
`choices_freePoint` (from `UniformChoices`); `Parts`, `partWeight` (from `Choices`);
`shapeInterpretation`, `shapeInterpretation_mem` (from `UniformRecords`); `Interpretation`,
`uniformPoints`, `tightInterpretations`, `leafGenerators` (from `Interpretations`); `LeafKind` (from
`RecordedBlockTests`); `markShape` (from `LeafFacts`); `RecAccepts` (from `AtomTests`);
`Formula.points` (from `BlockTests`); `signedOn` (from `InterfacePolars`); `AtOne.Term.Within` (from
`Prog/Symbols`); `Series.LiesOn`, `Configuration.out` (from `AtOne.Series`).
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

namespace AtOne

variable {Sym : Type u} [DecidableEq Sym]

/-! ## Wires and half wires -/

section Wires

variable {Atom : Type v}

/-- **A wire of one atom**: a clause whose literals are `i^+(y)` and `j^-(y)`, each once, at a
leaf `i` with the sign `+` and a leaf `j` with the sign `-` of one atom. -/
def IsWire (s : Sym → Sign) (atom : Sym → Atom) (E : Configuration Sym) : Prop :=
  ∃ (i j : Sym) (y : ℕ), s i = .pos ∧ s j = .neg ∧ atom i = atom j ∧
    E.literalCount i = 1 ∧ E.literalCount j = 1 ∧
    ∀ x : Literal Sym, Item.literal x ∈ Configuration.out E ↔
      x = ⟨.pos, i, .var y⟩ ∨ x = ⟨.neg, j, .var y⟩

/-- **A half wire**: a clause whose only literal is `j^-(y)`, once, at a leaf `j` with the sign
`-`. -/
def IsHalfWire (s : Sym → Sign) (E : Configuration Sym) : Prop :=
  ∃ (j : Sym) (y : ℕ), s j = .neg ∧ E.literalCount j = 1 ∧
    ∀ x : Literal Sym, Item.literal x ∈ Configuration.out E ↔ x = ⟨.neg, j, .var y⟩

/-- **A wire for the marks of the atoms is a wire of one atom**, when the marks of the atoms of
its leaves are different. -/
theorem IsWire.of_comp {Atom' : Type*} {f : Atom → Atom'} {s : Sym → Sign} {atom : Sym → Atom}
    {E : Configuration Sym} {L : Set Sym} (h : IsWire s (fun a => f (atom a)) E)
    (hL : E.leafSet ⊆ L) (hf : ∀ a ∈ L, ∀ b ∈ L, f (atom a) = f (atom b) → atom a = atom b) :
    IsWire s atom E := by
  obtain ⟨i, j, y, hi, hj, hij, hci, hcj, hx⟩ := h
  have hiE : i ∈ E.leafSet := show 0 < E.literalCount i by omega
  have hjE : j ∈ E.leafSet := show 0 < E.literalCount j by omega
  exact ⟨i, j, y, hi, hj, hf i (hL hiE) j (hL hjE) hij, hci, hcj, hx⟩

end Wires

/-! ## Marks that tell the atoms apart

The paper's marks are pairs `d_m = (c_0, t_m)` with different `t_m`; here, numerals over `c_0`. -/

omit [DecidableEq Sym] in
/-- **The numeral `k` over `n`**: `n` paired `k` times with itself on the left, a term without
variables. -/
def numeral (n : Sym) : ℕ → Term Sym
  | 0 => .symbol n
  | k + 1 => .pair (.symbol n) (numeral n k)

omit [DecidableEq Sym] in
/-- The numerals have no variables. -/
theorem vars_numeral (n : Sym) : ∀ k, (numeral n k).vars = []
  | 0 => rfl
  | k + 1 => by rw [numeral, Term.vars, vars_numeral n k]; rfl

omit [DecidableEq Sym] in
/-- Different numbers have different numerals. -/
theorem numeral_injective (n : Sym) : Function.Injective (numeral n) := by
  intro k k' h
  induction k generalizing k' with
  | zero =>
    cases k' with
    | zero => rfl
    | succ k' => cases h
  | succ k ih =>
    cases k' with
    | zero => cases h
    | succ k' =>
      rw [numeral, numeral, Term.pair.injEq] at h
      rw [ih h.2]

omit [DecidableEq Sym] in
/-- **Marks that tell the atoms of a finite set apart**: terms without variables, different from
`c_0 = n`, and different at different atoms of `A`. -/
theorem exists_marks_injOn {Atom : Type v} (n : Sym) (A : Finset Atom) :
    ∃ d : Atom → Term Sym, (∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) ∧
      ∀ α ∈ A, ∀ α' ∈ A, d α = d α' → α = α' := by
  classical
  refine ⟨fun α => numeral n ((if h : α ∈ A then (A.equivFin ⟨α, h⟩ : ℕ) else 0) + 1),
    fun α => ⟨vars_numeral n _, fun h => by cases h⟩, fun α hα α' hα' h => ?_⟩
  have h' := Nat.succ_injective (numeral_injective n h)
  rw [dite_eq_left hα, dite_eq_left hα'] at h'
  exact congrArg Subtype.val (A.equivFin.injective (Fin.ext h'))

/-! ## The slots for one more literal at `j`

With the counts `1` at a leaf `j` with the sign `-` and `0` elsewhere, the main clause of the
block of `j` has two slots at `j`, one at the mark of `j` and one at `c_0`, and one slot at each
other leaf with the sign `-`, at its mark. -/

section WireSlots

variable {s : Sym → Sign} {F : Formula Sym} {w : Switching F} {Atom : Type v}
  {d : Atom → Term Sym} {atom : Sym → Atom} {n : Sym} {k : Sym → ℕ}

/-- **The leaf of a slot is a leaf of `F`.** -/
theorem Slot.symbol_mem_leaves (hF : F.DistinctLeaves) {κ : Sym → LeafKind Sym}
    (r : Slot s κ w.blocks) : r.literal.symbol ∈ F.leaves :=
  (w.wellFormed hF).subset _ r.1.1.2 (mainBlock_literal r.getElem?_literal).1

/-- **The slot of the mark of a leaf**: the main clause of the block of a leaf `b` with the sign
`-` has the literal `b⁺(d)` of the mark of `b` at a slot. -/
theorem exists_slot_mark (hd : ∀ α, (d α).vars = []) {b : Sym} (hb : b ∈ F.leaves)
    (hs : s b = .neg) :
    ∃ r : Slot s (countKind s d atom n k) w.blocks, r.literal = ⟨.pos, b, d (atom b)⟩ := by
  obtain ⟨B, hB, hbB⟩ := Switching.exists_mem_blocks w hb
  obtain ⟨r, hr⟩ := Finset.card_pos.1 ((le_count_mainBlock (s := s) (atom := atom) (n := n)
    (k := k) hd hbB hs).2.trans (count_le_card_slot hB (x := ⟨.pos, b, d (atom b)⟩) hs))
  exact ⟨r, (Finset.mem_filter.1 hr).2⟩

/-- **A slot at `c_0`**: the main clause of the block of a leaf `b` with the sign `-` and a
positive count has the literal `b⁺(c_0)` at a slot. -/
theorem exists_slot_zero (hd : ∀ α, (d α).vars = []) {b : Sym} (hb : b ∈ F.leaves)
    (hs : s b = .neg) (hk : 1 ≤ k b) :
    ∃ r : Slot s (countKind s d atom n k) w.blocks, r.literal = ⟨.pos, b, .symbol n⟩ := by
  obtain ⟨B, hB, hbB⟩ := Switching.exists_mem_blocks w hb
  obtain ⟨r, hr⟩ := Finset.card_pos.1 (hk.trans ((le_count_mainBlock (s := s) (atom := atom)
    (n := n) (k := k) hd hbB hs).1.trans (count_le_card_slot hB (x := ⟨.pos, b, .symbol n⟩) hs)))
  exact ⟨r, (Finset.mem_filter.1 hr).2⟩

/-- **One slot at a leaf with the count `0`.** -/
theorem slot_eq_of_count_eq_zero (hF : F.DistinctLeaves) {b : Sym} (hk : k b = 0)
    {r r' : Slot s (countKind s d atom n k) w.blocks} (h : r.literal.symbol = b)
    (h' : r'.literal.symbol = b) : r = r' := by
  have hc := card_slot_symbol_le_countKind (s := s) (d := d) (atom := atom) (n := n) (k := k)
    (w := w) hF b
  rw [hk] at hc
  exact Finset.card_le_one.1 hc r (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) r'
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)

/-- **Two slots at a leaf with the count `1`**: a slot there is one of two different ones. -/
theorem slot_eq_or_eq_of_count_eq_one (hF : F.DistinctLeaves) {b : Sym} (hk : k b = 1)
    {r₁ r₂ r : Slot s (countKind s d atom n k) w.blocks} (h₁ : r₁.literal.symbol = b)
    (h₂ : r₂.literal.symbol = b) (h12 : r₁ ≠ r₂) (h : r.literal.symbol = b) :
    r = r₁ ∨ r = r₂ := by
  have hc := card_slot_symbol_le_countKind (s := s) (d := d) (atom := atom) (n := n) (k := k)
    (w := w) hF b
  rw [hk] at hc
  by_contra hne
  push Not at hne
  have hm : ∀ r' : Slot s (countKind s d atom n k) w.blocks, r'.literal.symbol = b →
      r' ∈ Finset.univ.filter fun r'' : Slot s (countKind s d atom n k) w.blocks =>
        r''.literal.symbol = b := fun r' h' => Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩
  have h3 := Finset.two_lt_card.2 ⟨r, hm r h, r₁, hm r₁ h₁, r₂, hm r₂ h₂, hne.1, hne.2, h12⟩
  omega

end WireSlots

/-! ## Slots that weigh at least the clauses that match

The converse of `slotWeight_le_matchWeight`, when every clause of the part that matches, of
nonzero weight, is a clause for the slot. -/

section SlotBounds

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {B : Finset (Finset Sym)} {L : Finset Sym}
  {u : Series Sym} {mark : Sym → Term Sym} {n : Sym} {hit : PosLeaf s L → Slot s κ B}
  {r : Slot s κ B}

/-- **A slot weighs at least the clauses of a part that match `g`**, when each of them of nonzero
weight is a clause for the slot. -/
theorem matchWeight_le_slotWeight {J : Set Sym} {g : Sym → Term Sym}
    (h : ∀ E, u E ≠ 0 → E.leafSet = J → Matches E g → SlotClause u mark n hit r E) :
    matchWeight u J g ≤ slotWeight u mark n hit r := by
  classical
  have e₁ : matchWeight u J g =
      ∑' E, {E : Configuration Sym | E.leafSet = J ∧ Matches E g}.indicator u E :=
    tsum_subtype {E : Configuration Sym | E.leafSet = J ∧ Matches E g} u
  have e₂ : slotWeight u mark n hit r =
      ∑' E, {E : Configuration Sym | SlotClause u mark n hit r E}.indicator u E :=
    tsum_subtype {E : Configuration Sym | SlotClause u mark n hit r E} u
  rw [e₁, e₂]
  refine tsum_le_tsum (Pi.le_def.2 fun E => ?_)
  by_cases hE : u E = 0
  · rw [Set.indicator_apply]
    split_ifs
    · rw [hE]
      exact zero_le
    · exact zero_le
  · by_cases hP : E.leafSet = J ∧ Matches E g
    · rw [Set.indicator_of_mem (show E ∈ {E : Configuration Sym | E.leafSet = J ∧ Matches E g}
        from hP), Set.indicator_of_mem (show E ∈ {E | SlotClause u mark n hit r E}
        from h E hE hP.1 hP.2)]
    · rw [Set.indicator_of_notMem (show E ∉ {E : Configuration Sym | E.leafSet = J ∧ Matches E g}
        from hP)]
      exact zero_le

/-- **A clause for a slot weighs at most the slot.** -/
theorem le_slotWeight {E : Configuration Sym} (h : SlotClause u mark n hit r E) :
    u E ≤ slotWeight u mark n hit r :=
  le_tsum (fun E : {E : Configuration Sym // SlotClause u mark n hit r E} => u E.1) ⟨E, h⟩

/-- **A slot with a clause has a nonzero weight.** -/
theorem slotWeight_ne_zero {E : Configuration Sym} (h : SlotClause u mark n hit r E) :
    slotWeight u mark n hit r ≠ 0 :=
  ((pos_iff_ne_zero.2 h.1).trans_le (le_slotWeight h)).ne'

end SlotBounds

/-! ## Literals -/

omit [DecidableEq Sym] in
/-- A literal with the sign `sgn`, the leaf `a` and the argument `t` is `a^sgn(t)`. -/
theorem Literal.eq_mk {x : Literal Sym} {sgn : Sign} {a : Sym} {t : Term Sym}
    (h₁ : x.sign = sgn) (h₂ : x.symbol = a) (h₃ : x.arg = t) : x = ⟨sgn, a, t⟩ := by
  cases x
  cases h₁
  cases h₂
  cases h₃
  rfl

/-- **The literal at a leaf with one literal**: two literals of a clause at a leaf where it has
one literal are one. -/
theorem Configuration.literal_eq_of_literalCount_eq_one {E : Configuration Sym} {a : Sym}
    (h : E.literalCount a = 1) {x x' : Literal Sym} (hx : Item.literal x ∈ Configuration.out E)
    (hx' : Item.literal x' ∈ Configuration.out E) (hxa : x.symbol = a) (hx'a : x'.symbol = a) :
    x = x' := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨q', hq'⟩ := List.mem_iff_getElem?.1 hx'
  have hle : countAt a (Configuration.out E) ≤ 1 := by
    rw [← Configuration.literalCount_eq_countAt_out, h]
  have e := eq_of_countAt_le_one hle hq hxa hq' hx'a
  rw [e, hq'] at hq
  simpa using hq.symm

omit [DecidableEq Sym] in
/-- **A term that matches `c_0` and a term other than `c_0` is a variable.** -/
theorem exists_var_of_subst {t e : Term Sym} {n : Sym} {σ₀ σ₁ : ℕ → Term Sym}
    (h₀ : t.subst σ₀ = .symbol n) (h₁ : t.subst σ₁ = e) (he : e ≠ .symbol n) :
    ∃ y, t = .var y := by
  cases t with
  | var y => exact ⟨y, rfl⟩
  | symbol c =>
    have h₀' : Term.symbol c = .symbol n := h₀
    have h₁' : Term.symbol c = e := h₁
    exact absurd (h₁'.symm.trans h₀') he
  | pair a b => cases h₀

/-! ## The case analysis at the record focus -/

section RecordFocus

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {o : Sym}

/-- **The case analysis of step (f): the arguments at the leaves with the sign `+` are the
variable at the leaf with the sign `-`** (the theorem "Tight types at F_rec" (LOG-154), being
placed in Paper III (Logic) Section 5.6). For a point `u` of the type of `F` in `A_#^d`, with the
marks `d`, terms without variables different from `c_0 = n`, with steps (b), (c) and (e), and
variables at the leaves with the sign `+` (step (d)): if a clause `E₀` of `u` has a variable `y`
at its leaf `j` with the sign `-`, its argument at every leaf with the sign `+` is `y`. Otherwise,
at the counts `1` at `j` and `0` elsewhere, the map `hit₁` that sends every leaf with the sign `+`
to the slot of the mark of the leaf with the sign `-` of its part has a product at least `1`, by
`D = A_J = 1`; the map `hit₂` that sends the leaves of `E₀` with another argument to the slot
`r₂` at `c_0` instead has a positive product, as `E₀` is a clause for both slots at `j`; so
`Σ_hit ∏_r W(hit⁻¹(r); e_r) > 1`, against `tsum_slotWeight_countPoint`. -/
theorem positiveArgs_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) (atom : Sym → Atom)
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hcover : ∀ a ∈ F.leaves, ∃ E, u E ≠ 0 ∧ a ∈ E.leafSet)
    (hprod : Finite (Parts u) ∧ ∏ᶠ K : Parts u, partWeight u K.1 = 1)
    (hneg : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∃ a ∈ E.leafSet, s a = .neg ∧
      ∀ b ∈ E.leafSet, s b = .neg → b = a)
    (hvar : ∀ E, u E ≠ 0 → ∀ x : Literal Sym, Item.literal x ∈ Configuration.out E →
      s x.symbol = .pos → ∃ z, x.arg = .var z)
    {E₀ : Configuration Sym} (hE₀ : u E₀ ≠ 0) {xj : Literal Sym}
    (hxj : Item.literal xj ∈ Configuration.out E₀) (hsj : s xj.symbol = .neg) {y : ℕ}
    (hy : xj.arg = .var y) {x : Literal Sym} (hx : Item.literal x ∈ Configuration.out E₀)
    (hsx : s x.symbol = .pos) : x.arg = .var y := by
  classical
  by_contra hxy
  obtain ⟨j, hjdef⟩ : ∃ j, xj.symbol = j := ⟨_, rfl⟩
  rw [hjdef] at hsj
  have hj : j ∈ E₀.leafSet := hjdef ▸ Configuration.symbol_mem_leafSet hxj
  have hjF : j ∈ F.leaves := hsub E₀ hE₀ hj
  have hPW := partWeights_countPoint hn s hF hd atom hu hlies hone hsub hpart hprod hneg
  obtain ⟨-, -, -, ⟨σ₀, hσ₀⟩, ⟨σ₁, hσ₁⟩⟩ := hPW E₀ hE₀ ⟨j, hj⟩
  -- the leaves with the sign `-` of a clause are one
  have hsame : ∀ E, u E ≠ 0 → ∀ b ∈ E.leafSet, s b = .neg → ∀ b' ∈ E.leafSet, s b' = .neg →
      b = b' := by
    intro E hE b hb hsb b' hb' hsb'
    obtain ⟨c, -, -, hc⟩ := hneg E hE ⟨b, hb⟩
    exact (hc b hb hsb).trans (hc b' hb' hsb').symm
  -- the literals of `E₀` at one leaf are one
  have hlit : ∀ x' x'' : Literal Sym, Item.literal x' ∈ Configuration.out E₀ →
      Item.literal x'' ∈ Configuration.out E₀ → x'.symbol = x''.symbol → x' = x'' :=
    fun x' x'' h' h'' e => Configuration.literal_eq_of_literalCount_eq_one
      (hone E₀ hE₀ _ (Configuration.symbol_mem_leafSet h')) h' h'' rfl e.symm
  have hlitj : ∀ x', Item.literal x' ∈ Configuration.out E₀ → s x'.symbol = .neg → x' = xj :=
    fun x' h' hs' => hlit x' xj h' hxj ((hsame E₀ hE₀ _ (Configuration.symbol_mem_leafSet h') hs'
      j hj hsj).trans hjdef.symm)
  -- a leaf with the argument `y` has the mark of `j`
  have hmarkj : ∀ x', Item.literal x' ∈ Configuration.out E₀ → x'.arg = .var y →
      d (atom x'.symbol) = d (atom j) := fun x' h' hy' => by
    have e₁ := hσ₁ x' h'
    have e₂ := hσ₁ xj hxj
    rw [hy'] at e₁
    rw [hy, hjdef] at e₂
    exact e₁.symm.trans e₂
  -- the counts `1` at `j` and `0` elsewhere, and the slots
  let k : Sym → ℕ := fun a => if a = j then 1 else 0
  have hkj : k j = 1 := ite_eq_left rfl
  have hkb : ∀ b, b ≠ j → k b = 0 := fun b hb => ite_eq_right hb
  let w := Switching.leftmost F
  have hsum := tsum_slotWeight_countPoint hn s hF hd atom k hu hlies hone hpart hneg w
  obtain ⟨r₁, hr₁⟩ := exists_slot_mark (w := w) (atom := atom) (n := n) (k := k)
    (fun α => (hd α).1) hjF hsj
  obtain ⟨r₂, hr₂⟩ := exists_slot_zero (w := w) (atom := atom) (n := n) (k := k)
    (fun α => (hd α).1) hjF hsj hkj.ge
  have hr₁s : r₁.literal.symbol = j := by rw [hr₁]
  have hr₂s : r₂.literal.symbol = j := by rw [hr₂]
  have hr₁a : r₁.literal.arg = d (atom j) := by rw [hr₁]
  have hr₂a : r₂.literal.arg = .symbol n := by rw [hr₂]
  have h12 : r₁ ≠ r₂ := fun e => (hd (atom j)).2 (hr₁a.symm.trans (by rw [e, hr₂a]))
  have hmk₁ : r₁.literal.arg = d (atom r₁.literal.symbol) := by rw [hr₁a, hr₁s]
  have hnmk₂ : ∀ r : Slot s (countKind s d atom n k) w.blocks,
      r.literal.arg = d (atom r.literal.symbol) → r ≠ r₂ := fun r hr e => by
    rw [e, hr₂a, hr₂s] at hr
    exact (hd _).2 hr.symm
  -- a slot is the slot of the mark of its leaf, or `r₂`
  have hcases : ∀ r : Slot s (countKind s d atom n k) w.blocks,
      r.literal.arg = d (atom r.literal.symbol) ∨ r = r₂ := by
    intro r
    obtain ⟨r', hr'⟩ := exists_slot_mark (w := w) (atom := atom) (n := n) (k := k)
      (fun α => (hd α).1) (Slot.symbol_mem_leaves hF r) r.sign_literal
    have hr's : r'.literal.symbol = r.literal.symbol := by rw [hr']
    have hmk' : r'.literal.arg = d (atom r'.literal.symbol) := by rw [hr']
    by_cases hrj : r.literal.symbol = j
    · rcases slot_eq_or_eq_of_count_eq_one hF hkj (hr's.trans hrj) hr₂s (hnmk₂ r' hmk') hrj with
        h | h
      · left
        rw [h]
        exact hmk'
      · exact Or.inr h
    · left
      rw [slot_eq_of_count_eq_zero (r := r) (r' := r') hF (hkb _ hrj) rfl hr's]
      exact hmk'
  -- two slots of marks at one leaf are one
  have hmkuniq : ∀ r r' : Slot s (countKind s d atom n k) w.blocks,
      r.literal.symbol = r'.literal.symbol → r.literal.arg = d (atom r.literal.symbol) →
        r'.literal.arg = d (atom r'.literal.symbol) → r = r' := by
    intro r r' e hr hr'
    by_cases hrj : r.literal.symbol = j
    · rcases slot_eq_or_eq_of_count_eq_one hF hkj hrj hr₂s (hnmk₂ r hr) (e.symm.trans hrj) with
        h | h
      · exact h.symm
      · exact absurd h (hnmk₂ r' hr')
    · exact slot_eq_of_count_eq_zero (r := r) (r' := r') hF (hkb _ hrj) rfl e.symm
  -- the map `hit₁`: every leaf with the sign `+` to the slot of the mark of the leaf with the
  -- sign `-` of its part
  have hex : ∀ a : PosLeaf s F.leaves, ∃ r : Slot s (countKind s d atom n k) w.blocks,
      r.literal.arg = d (atom r.literal.symbol) ∧
        ∃ E, u E ≠ 0 ∧ a.1 ∈ E.leafSet ∧ r.literal.symbol ∈ E.leafSet := by
    intro a
    obtain ⟨E, hE, haE⟩ := hcover a.1 a.2.1
    obtain ⟨b, hbE, hsb, -⟩ := hneg E hE ⟨_, haE⟩
    obtain ⟨r, hr⟩ := exists_slot_mark (w := w) (atom := atom) (n := n) (k := k)
      (fun α => (hd α).1) (hsub E hE hbE) hsb
    exact ⟨r, by rw [hr], E, hE, haE, by rw [hr]; exact hbE⟩
  choose hit₁ hhit₁ using hex
  have H1 : ∀ r : Slot s (countKind s d atom n k) w.blocks,
      r.literal.arg = d (atom r.literal.symbol) → ∀ E, u E ≠ 0 → r.literal.symbol ∈ E.leafSet →
        ∀ a, hit₁ a = r ↔ a.1 ∈ E.leafSet := by
    intro r hr E hE hrE a
    obtain ⟨hm, E', hE', haE', hrE'⟩ := hhit₁ a
    constructor
    · intro e
      rw [← e] at hrE
      rw [leafSet_eq_of_mem hpart hE hE' hrE hrE']
      exact haE'
    · intro haE
      have e' : E'.leafSet = E.leafSet := leafSet_eq_of_mem hpart hE' hE haE' haE
      have hrE'' : (hit₁ a).literal.symbol ∈ E.leafSet := by
        rw [← e']
        exact hrE'
      exact hmkuniq _ _ (hsame E hE _ hrE'' (hit₁ a).sign_literal _ hrE r.sign_literal) hm hr
  have hit₁_ne₂ : ∀ a, hit₁ a ≠ r₂ := fun a => hnmk₂ _ (hhit₁ a).1
  have hit₁_E₀ : ∀ a : PosLeaf s F.leaves, a.1 ∈ E₀.leafSet → hit₁ a = r₁ := fun a ha =>
    (H1 r₁ hmk₁ E₀ hE₀ (by rw [hr₁s]; exact hj) a).2 ha
  -- the slots of marks and the slot `r₂` weigh at least `1` for maps like `hit₁`
  have hFBmark : ∀ (hit : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks)
      (r : Slot s (countKind s d atom n k) w.blocks), r.literal.arg = d (atom r.literal.symbol) →
        ∀ E, u E ≠ 0 → r.literal.symbol ∈ E.leafSet → (∀ a, hit a = r ↔ a.1 ∈ E.leafSet) →
          1 ≤ slotWeight u (fun a => d (atom a)) n hit r := by
    intro hit r hr E hE hrE hhit
    rw [← (hPW E hE ⟨_, hrE⟩).2.2.1]
    refine matchWeight_le_slotWeight fun E' hE' hJ hM => ⟨hE', by rw [hJ]; exact hrE,
      fun a ha => by rw [hJ]; exact (hhit a).1 ha, hM.congr fun c hc => ?_⟩
    have hcE : c ∈ E.leafSet := by
      rw [← hJ]
      exact hc
    cases hsc : s c with
    | pos =>
      have hcF : c ∈ F.leaves := hsub E' hE' hc
      rw [slotTarget_of_hit ⟨hcF, hsc⟩ ((hhit ⟨c, hcF, hsc⟩).2 hcE)]
    | neg =>
      have hcr : c = r.literal.symbol := hsame E hE c hcE hsc _ hrE r.sign_literal
      rw [slotTarget_of_eq hcr, hr, hcr]
  have hFBfree : ∀ (hit : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks)
      (r : Slot s (countKind s d atom n k) w.blocks), r.literal.arg = .symbol n →
        (∀ a, hit a ≠ r) → ∀ E, u E ≠ 0 → r.literal.symbol ∈ E.leafSet →
          1 ≤ slotWeight u (fun a => d (atom a)) n hit r := by
    intro hit r hr hfree E hE hrE
    rw [← (hPW E hE ⟨_, hrE⟩).2.1]
    exact matchWeight_le_slotWeight fun E' hE' hJ hM => ⟨hE', by rw [hJ]; exact hrE,
      fun a ha => absurd ha (hfree a), hM.congr fun c _ => (slotTarget_of_free hr hfree c).symm⟩
  -- the product of `hit₁` is at least `1`
  have hP₁ : 1 ≤ ∏ r, slotWeight u (fun a => d (atom a)) n hit₁ r := by
    refine Finset.one_le_prod fun r _ => ?_
    rcases hcases r with hr | hr
    · obtain ⟨E, hE, hrE⟩ := hcover _ (Slot.symbol_mem_leaves hF r)
      exact hFBmark hit₁ r hr E hE hrE (H1 r hr E hE hrE)
    · rw [hr]
      exact hFBfree hit₁ r₂ hr₂a hit₁_ne₂ E₀ hE₀ (by rw [hr₂s]; exact hj)
  -- the map `hit₂`: the leaves of `E₀` whose argument is not `y` to `r₂`
  let Bad : Sym → Prop := fun a => ∃ x', Item.literal x' ∈ Configuration.out E₀ ∧
    x'.symbol = a ∧ x'.arg ≠ .var y
  let hit₂ : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks :=
    fun a => if Bad a.1 then r₂ else hit₁ a
  have hBad_mem : ∀ a, Bad a → a ∈ E₀.leafSet := fun a ⟨x', h', e', _⟩ =>
    e' ▸ Configuration.symbol_mem_leafSet h'
  have hit₂_bad : ∀ a : PosLeaf s F.leaves, Bad a.1 → hit₂ a = r₂ := fun a h => ite_eq_left h
  have hit₂_good : ∀ a : PosLeaf s F.leaves, ¬ Bad a.1 → hit₂ a = hit₁ a :=
    fun a h => ite_eq_right h
  have hxF : x.symbol ∈ F.leaves := hsub E₀ hE₀ (Configuration.symbol_mem_leafSet hx)
  have hne : hit₁ ≠ hit₂ := fun e => by
    have h₂ := hit₂_bad ⟨x.symbol, hxF, hsx⟩ ⟨x, hx, rfl, hxy⟩
    rw [← e, hit₁_E₀ _ (Configuration.symbol_mem_leafSet hx)] at h₂
    exact h12 h₂
  -- `E₀` is a clause for `r₁` and for `r₂`
  have hgood : ∀ x', Item.literal x' ∈ Configuration.out E₀ → x'.arg = .var y →
      ¬ Bad x'.symbol := fun x' h' hy' ⟨x'', h'', e'', hne''⟩ =>
    hne'' (by rw [hlit x'' x' h'' h' e'', hy'])
  have hbad : ∀ x', Item.literal x' ∈ Configuration.out E₀ → x'.arg ≠ .var y → Bad x'.symbol :=
    fun x' h' hy' => ⟨x', h', rfl, hy'⟩
  have hC₂ : SlotClause u (fun a => d (atom a)) n hit₂ r₂ E₀ := by
    refine ⟨hE₀, by rw [hr₂s]; exact hj, fun a e => ?_, Function.update σ₁ y (.symbol n),
      fun x' hx' => ?_⟩
    · by_cases hb : Bad a.1
      · exact hBad_mem _ hb
      · rw [hit₂_good a hb] at e
        exact absurd e (hit₁_ne₂ a)
    · cases hs' : s x'.symbol with
      | neg =>
        have e := hlitj x' hx' hs'
        rw [e, hy, Term.subst_var, Function.update_self,
          slotTarget_of_eq (by rw [hjdef, hr₂s]), hr₂a]
      | pos =>
        have hx'F : x'.symbol ∈ F.leaves := hsub E₀ hE₀ (Configuration.symbol_mem_leafSet hx')
        obtain ⟨z, hz⟩ := hvar E₀ hE₀ x' hx' hs'
        by_cases hzy : z = y
        · rw [hz, hzy, Term.subst_var, Function.update_self, slotTarget_of_ne ⟨hx'F, hs'⟩
            (by rw [hit₂_good ⟨x'.symbol, hx'F, hs'⟩ (hgood x' hx' (by rw [hz, hzy]))]
                exact hit₁_ne₂ _)]
        · have hzy' : x'.arg ≠ .var y := by
            rw [hz]
            exact fun e => hzy (Term.var.inj e)
          rw [hz, Term.subst_var, Function.update_of_ne hzy, slotTarget_of_hit ⟨hx'F, hs'⟩
            (hit₂_bad ⟨x'.symbol, hx'F, hs'⟩ (hbad x' hx' hzy'))]
          have e := hσ₁ x' hx'
          rw [hz, Term.subst_var] at e
          exact e
  have hC₁ : SlotClause u (fun a => d (atom a)) n hit₂ r₁ E₀ := by
    refine ⟨hE₀, by rw [hr₁s]; exact hj, fun a e => ?_, Function.update σ₀ y (d (atom j)),
      fun x' hx' => ?_⟩
    · by_cases hb : Bad a.1
      · exact hBad_mem _ hb
      · rw [hit₂_good a hb] at e
        obtain ⟨-, E', hE', haE', hrE'⟩ := hhit₁ a
        rw [e, hr₁s] at hrE'
        rw [leafSet_eq_of_mem hpart hE₀ hE' hj hrE']
        exact haE'
    · cases hs' : s x'.symbol with
      | neg =>
        have e := hlitj x' hx' hs'
        rw [e, hy, Term.subst_var, Function.update_self,
          slotTarget_of_eq (by rw [hjdef, hr₁s]), hr₁a]
      | pos =>
        have hx'F : x'.symbol ∈ F.leaves := hsub E₀ hE₀ (Configuration.symbol_mem_leafSet hx')
        obtain ⟨z, hz⟩ := hvar E₀ hE₀ x' hx' hs'
        by_cases hzy : z = y
        · have hy' : x'.arg = .var y := by rw [hz, hzy]
          rw [hz, hzy, Term.subst_var, Function.update_self, slotTarget_of_hit ⟨hx'F, hs'⟩
            ((hit₂_good ⟨x'.symbol, hx'F, hs'⟩ (hgood x' hx' hy')).trans
              (hit₁_E₀ _ (Configuration.symbol_mem_leafSet hx')))]
          exact (hmarkj x' hx' hy').symm
        · have hzy' : x'.arg ≠ .var y := by
            rw [hz]
            exact fun e => hzy (Term.var.inj e)
          rw [hz, Term.subst_var, Function.update_of_ne hzy, slotTarget_of_ne ⟨hx'F, hs'⟩
            (by rw [hit₂_bad ⟨x'.symbol, hx'F, hs'⟩ (hbad x' hx' hzy')]; exact h12.symm)]
          have e := hσ₀ x' hx'
          rw [hz, Term.subst_var] at e
          exact e
  -- the product of `hit₂` is not `0`
  have hP₂ : ∏ r, slotWeight u (fun a => d (atom a)) n hit₂ r ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun r _ => ?_
    by_cases e₁ : r = r₁
    · rw [e₁]
      exact slotWeight_ne_zero hC₁
    by_cases e₂ : r = r₂
    · rw [e₂]
      exact slotWeight_ne_zero hC₂
    rcases hcases r with hr | hr
    · obtain ⟨E, hE, hrE⟩ := hcover _ (Slot.symbol_mem_leaves hF r)
      refine (zero_lt_one.trans_le (hFBmark hit₂ r hr E hE hrE fun a => ?_)).ne'
      rw [← H1 r hr E hE hrE a]
      by_cases hb : Bad a.1
      · rw [hit₂_bad a hb, hit₁_E₀ a (hBad_mem _ hb)]
        exact ⟨fun h => absurd h.symm e₂, fun h => absurd h.symm e₁⟩
      · rw [hit₂_good a hb]
    · exact absurd hr e₂
  -- so the sum exceeds `1`
  have hle := sum_le_tsum
    (f := fun hit : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks =>
      ∏ r, slotWeight u (fun a => d (atom a)) n hit r) {hit₁, hit₂}
  rw [Finset.sum_pair hne, hsum] at hle
  have h' : 1 + ∏ r, slotWeight u (fun a => d (atom a)) n hit₂ r ≤ 1 + 0 := by
    rw [add_zero]
    exact (add_le_add hP₁ le_rfl).trans hle
  exact hP₂ (le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h') zero_le)

/-- **Step (f) at the record focus: every clause with literals is a wire or a half wire** (the
theorem "Tight types at F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6). For a
point `u` of the type of `F` in `A_#^d`, with the marks `d`, terms without variables different
from `c_0 = n`, with steps (b) to (e): every clause of `u` with literals is a half wire, or a wire
between a leaf with the sign `+` and a leaf with the sign `-` that have the same mark. The
argument at the leaf with the sign `-` is a variable, as it matches `c_0` and the mark there
(`exists_var_of_subst`); the arguments at the leaves with the sign `+` are that variable
(`positiveArgs_countPoint`), and they are different (step (d)), so there is one of them at
most. -/
theorem wires_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) (atom : Sym → Atom)
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hcover : ∀ a ∈ F.leaves, ∃ E, u E ≠ 0 ∧ a ∈ E.leafSet)
    (hprod : Finite (Parts u) ∧ ∏ᶠ K : Parts u, partWeight u K.1 = 1)
    (hneg : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∃ a ∈ E.leafSet, s a = .neg ∧
      ∀ b ∈ E.leafSet, s b = .neg → b = a)
    (hargs : ∀ E, u E ≠ 0 → ∀ (q : ℕ) (x : Literal Sym),
      (Configuration.out E)[q]? = some (.literal x) → s x.symbol = .pos →
        (∃ z, x.arg = .var z) ∧ ∀ (q' : ℕ) (x' : Literal Sym),
          (Configuration.out E)[q']? = some (.literal x') → s x'.symbol = .pos → q' ≠ q →
            x'.arg ≠ x.arg) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty → IsWire s (fun a => d (atom a)) E ∨ IsHalfWire s E := by
  intro E hE hne
  obtain ⟨j, hj, hsj, -⟩ := hneg E hE hne
  have hcj := hone E hE j hj
  obtain ⟨qj, xj, hqj, hxjs⟩ := exists_getElem?_of_countAt_pos (a := j)
    (L := Configuration.out E) (by rw [← Configuration.literalCount_eq_countAt_out, hcj]; omega)
  have hxj := List.mem_of_getElem? hqj
  have hsxj : s xj.symbol = .neg := by rw [hxjs]; exact hsj
  obtain ⟨-, -, -, ⟨σ₀, hσ₀⟩, ⟨σ₁, hσ₁⟩⟩ :=
    partWeights_countPoint hn s hF hd atom hu hlies hone hsub hpart hprod hneg E hE hne
  obtain ⟨y, hy⟩ := exists_var_of_subst (hσ₀ xj hxj) (hσ₁ xj hxj) (hd _).2
  have hvar : ∀ E, u E ≠ 0 → ∀ x : Literal Sym, Item.literal x ∈ Configuration.out E →
      s x.symbol = .pos → ∃ z, x.arg = .var z := fun E hE x hx hs => by
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hx
    exact (hargs E hE q x hq hs).1
  have hpos : ∀ x, Item.literal x ∈ Configuration.out E → s x.symbol = .pos → x.arg = .var y :=
    fun x hx hsx => positiveArgs_countPoint hn s hF hd atom hu hlies hone hsub hpart hcover hprod
      hneg hvar hE hxj hsxj hy hx hsx
  have hsign : ∀ x, Item.literal x ∈ Configuration.out E → x.sign = s x.symbol :=
    fun x hx => (hlies E hE (Configuration.head_mem_heads hx)).2
  have hlitj : ∀ x, Item.literal x ∈ Configuration.out E → s x.symbol = .neg → x = xj := by
    intro x hx hsx
    obtain ⟨c, -, -, hc⟩ := hneg E hE hne
    exact Configuration.literal_eq_of_literalCount_eq_one hcj hx hxj
      ((hc _ (Configuration.symbol_mem_leafSet hx) hsx).trans (hc j hj hsj).symm) hxjs
  have hxj_mk : xj = ⟨.neg, j, .var y⟩ := Literal.eq_mk ((hsign xj hxj).trans hsxj) hxjs hy
  by_cases hi : ∃ x, Item.literal x ∈ Configuration.out E ∧ s x.symbol = .pos
  · obtain ⟨xi, hxi, hsi⟩ := hi
    obtain ⟨qi, hqi⟩ := List.mem_iff_getElem?.1 hxi
    have hxi_eq : ∀ x, Item.literal x ∈ Configuration.out E → s x.symbol = .pos → x = xi := by
      intro x hx hsx
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hx
      by_contra hne'
      have hq' : q ≠ qi := fun e => hne' (by
        rw [e, hqi] at hq
        simpa using hq.symm)
      exact (hargs E hE qi xi hqi hsi).2 q x hq hsx hq'
        ((hpos x hx hsx).trans (hpos xi hxi hsi).symm)
    have hxi_mk : xi = ⟨.pos, xi.symbol, .var y⟩ :=
      Literal.eq_mk ((hsign xi hxi).trans hsi) rfl (hpos xi hxi hsi)
    left
    refine ⟨xi.symbol, j, y, hsi, hsj, ?_, hone E hE _ (Configuration.symbol_mem_leafSet hxi), hcj,
      fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have e₁ := hσ₁ xi hxi
      have e₂ := hσ₁ xj hxj
      rw [hpos xi hxi hsi] at e₁
      rw [hy, hxjs] at e₂
      exact e₁.symm.trans e₂
    · cases hsx : s x.symbol with
      | pos => exact Or.inl ((hxi_eq x hx hsx).trans hxi_mk)
      | neg => exact Or.inr ((hlitj x hx hsx).trans hxj_mk)
    · rcases hx with rfl | rfl
      · rw [← hxi_mk]
        exact hxi
      · rw [← hxj_mk]
        exact hxj
  · right
    push Not at hi
    refine ⟨j, y, hsj, hcj, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · cases hsx : s x.symbol with
      | pos => exact absurd hsx (hi x hx)
      | neg => exact (hlitj x hx hsx).trans hxj_mk
    · rw [hx, ← hxj_mk]
      exact hxj

end RecordFocus

/-! ## Uniform points -/

section Uniform

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {o : Sym}

/-- **Step (f) for uniform points** (the theorem "Tight types at F_rec" (LOG-154), being placed
in Paper III (Logic) Section 5.6): for a uniform point `u` of `F` for a class of interpretations
that contains the free interpretation and `A_#^d`, with marks `d` that tell the atoms of the
leaves apart, every clause of `u` with literals is a wire of one atom or a half wire, times
record-free plain terms, and the clauses with its set of leaves weigh `ω_J = 1`. Steps (b) to (e)
come from the free interpretation and `A_#^d`, the partition among them. -/
theorem wires_uniform {Cl : Set (Interpretation Atom Sym)} {atom : Sym → Atom} (y : ℕ)
    (hfree : shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}) ∈ Cl)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n)
    (hdinj : ∀ a ∈ F.leaves, ∀ b ∈ F.leaves, d (atom a) = d (atom b) → atom a = atom b)
    (hcount : shapeInterpretation m o (fun _ => .pos)
      (fun α => Set.range (markShape (d α) (.symbol n))) ∈ Cl)
    (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      (IsWire s atom E ∨ IsHalfWire s E) ∧
        (∀ t, Item.term t ∈ Configuration.out E → AtOne.Term.Within (· ≠ m) t) ∧
        partWeight u E.leafSet = 1 := by
  have hfreePts := hu.2 _ hfree
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := leafPartition_freePoint y hn s hF hfreePts
  have hc := choices_freePoint y hn s hF hfreePts
  intro E hE hne
  refine ⟨(wires_countPoint hn s hF hd atom (hu.2 _ hcount) hu.1 hb₁ hb₂ hb₃ hb₄ hc.1
    (negativeLeaf_uniform y hfree hd hcount hn s hF hu) (leafArguments_free y hfree hn s hF hu)
    E hE hne).imp (fun h => h.of_comp (hb₂ E hE) hdinj) id, hc.2 E hE hne,
    (partWeights_uniform y hfree hd hcount hn s hF hu E hE hne).1⟩

/-- **Step (f) for the uniform points of the theorem "Tight types at F_rec"** (LOG-154), being
placed in Paper III (Logic) Section 5.6, with the tight interpretations: every clause of `u` with
literals is a wire of one atom or a half wire, times record-free plain terms, and the clauses with
its set of leaves weigh `ω_J = 1`. The marks are numerals, different at the atoms of the
leaves. -/
theorem wires_tight {atom : Sym → Atom} (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {u : Series Sym} (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      (IsWire s atom E ∨ IsHalfWire s E) ∧
        (∀ t, Item.term t ∈ Configuration.out E → AtOne.Term.Within (· ≠ m) t) ∧
        partWeight u E.leafSet = 1 := by
  classical
  obtain ⟨d, hd, hdinj⟩ := exists_marks_injOn n (F.leaves.image atom)
  exact wires_uniform 0 (shapeInterpretation_mem m o _ _) hd
    (fun a ha b hb h => hdinj _ (Finset.mem_image_of_mem atom ha) _
      (Finset.mem_image_of_mem atom hb) h) (shapeInterpretation_mem m o _ _) hn s hF hu

end Uniform

end AtOne

end Contraction
