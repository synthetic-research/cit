import TranscendentalSyntax.Execution.Gluing
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.UniformRecords

/-!
# One link at each leaf

The last sentence of step (a) of the proof of the theorem "Tight types at F_rec" (LOG-154), being
placed in Paper III (Logic) Section 5.6: "an accepted interaction with a main clause then has one
link at each leaf, as each main clause has one literal at each leaf of its block, and the literals
of `u` at that leaf can be linked only to it." It holds when each leaf part has one literal, the
kinds `single` and `polarSingle` of `RecordedBlockTests`.

* **Literals at a symbol** (`literalAt`, `countAt`, `Configuration.literalCount`): the number of
  literals at a symbol does not depend on the list of a configuration, and adds up under the
  product (`Configuration.literalCount_mul`, `Configuration.literalCount_prod`).
* **The blocks of a switching cover the leaves** (`Switching.exists_mem_blocks`), which
  `Switchings` does not need; and a switching exists (`Switching.leftmost`).
* **One link at each leaf, for any series** (`exists_leafLink`, `existsUnique_link`): in
  `ρ + Σ_j τ_j`, with `ρ` on the leaves `R` with the signs `s`, each `τ_j` one configuration `C_j`
  of the weight `1` on `R` with the other signs, and one literal at each leaf among all the
  `C_j`, an accepted interaction with one instance of each `τ_j` has exactly one link at each
  leaf `a`. It joins the literal at `a` of the instance of the `C_j` that has it to a literal at
  `a` of a clause of `ρ`, and every literal at `a` of a clause of `ρ` in the interaction is that
  end (`LeafLink.eq_point`). The links at different leaves differ (`LeafLink.symbol_eq`).
* **At the record focus** (`exists_leafLink_blockTests`, `existsUnique_link_blockTests`): for a
  point `u` of `F` in the types of the generated and polar leaves, kinds `single` and
  `polarSingle` at every leaf, and any switching, an accepted interaction of `u` with the main
  clauses that contains one of them has exactly one link at each leaf.

Package declarations used: `countProgramme`, `countLabel`, `CountIndex`, `labelledProgramme`
(from `RecordsCount`); `labelCount` (from `LabelledClasses`); `recordsCount_blockTests`,
`pointAndAux`, `mainClause` (from `UniformRecords`); `LeafKind`, `kindMain`, `kindAux`,
`kindGenerators`, `signedShape` (from `RecordedBlockTests` and `ShapeTests`); `Switching`,
`Switching.blocks`, `Switching.wellFormed`, `Formula.leaves` (from `Switchings`);
`Formula.liesOn_of_mem_points` (from `BlockTests`); `signedOn`, `flipSigns`,
`Configuration.heads_mul`, `Configuration.heads_prod_subset` (from `InterfacePolars`);
`Configuration`, `Variant`, `mulRep`, `Configuration.mk_mul_mk`, `Configuration.out`,
`Configuration.heads`, `Series.single`, `Series.single_apply_ne_zero_iff`. Core declarations
used: `Interaction.Accepted`, `Interaction.literal_eq_some`, `Interaction.item_eq_some`,
`Interaction.mem_endpoints`, `Interaction.link_eq_of_mem`, `two_le_countP` (from
`Execution/Gluing.lean`), `Sign.flip_ne`, `Sign.ne_iff_eq_flip`.
-/

namespace Contraction

open TranscendentalSyntax

universe u

variable {Sym : Type u} [DecidableEq Sym]

/-! ## Literals at a symbol -/

/-- Whether an item is a literal at the symbol `a`. -/
def literalAt (a : Sym) : Item Sym → Bool
  | .term _ => false
  | .literal x => decide (x.symbol = a)

@[simp] theorem literalAt_term (a : Sym) (t : Term Sym) : literalAt a (.term t) = false := rfl

@[simp] theorem literalAt_literal (a : Sym) (x : Literal Sym) :
    literalAt a (.literal x) = decide (x.symbol = a) := rfl

theorem literalAt_rename (a : Sym) (f : ℕ → ℕ) (x : Item Sym) :
    literalAt a (x.rename f) = literalAt a x := by
  cases x <;> rfl

theorem literalAt_eq_true {a : Sym} {x : Item Sym} :
    literalAt a x = true ↔ ∃ y : Literal Sym, x = .literal y ∧ y.symbol = a := by
  cases x with
  | term t => simp
  | literal y => simp

/-- The number of literals at `a` of a list. -/
def countAt (a : Sym) (L : Clause Sym) : ℕ :=
  L.countP (literalAt a)

theorem countAt_map_rename (a : Sym) (f : ℕ → ℕ) (L : Clause Sym) :
    countAt a (L.map (Item.rename f)) = countAt a L := by
  rw [countAt, countAt, List.countP_map]
  congr 1
  funext x
  exact literalAt_rename a f x

theorem countAt_of_variant {a : Sym} {L L' : Clause Sym} (h : Variant L L') :
    countAt a L = countAt a L' := by
  obtain ⟨σ, hσ⟩ := h
  rw [← countAt_map_rename a σ L]
  exact List.Perm.countP_eq _ hσ

theorem countAt_singleton (a : Sym) (x : Literal Sym) :
    countAt a [.literal x] = if x.symbol = a then 1 else 0 := by
  by_cases h : x.symbol = a <;> simp [countAt, h]

/-- A positive count gives a position of a literal at `a`. -/
theorem exists_getElem?_of_countAt_pos {a : Sym} {L : Clause Sym} (h : 0 < countAt a L) :
    ∃ (q : ℕ) (x : Literal Sym), L[q]? = some (Item.literal x) ∧ x.symbol = a := by
  obtain ⟨y, hy, hya⟩ := List.countP_pos_iff.1 h
  obtain ⟨x, rfl, hx⟩ := literalAt_eq_true.1 hya
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hy
  exact ⟨q, x, hq, hx⟩

theorem countAt_pos_of_getElem? {a : Sym} {L : Clause Sym} {q : ℕ} {x : Literal Sym}
    (hq : L[q]? = some (Item.literal x)) (hx : x.symbol = a) : 0 < countAt a L :=
  List.countP_pos_iff.2 ⟨_, List.mem_of_getElem? hq, by simp [hx]⟩

/-- With at most one literal at `a`, two positions of literals at `a` are the same. -/
theorem eq_of_countAt_le_one {a : Sym} {L : Clause Sym} (h : countAt a L ≤ 1) {q q' : ℕ}
    {x x' : Literal Sym} (hq : L[q]? = some (Item.literal x)) (hx : x.symbol = a)
    (hq' : L[q']? = some (Item.literal x')) (hx' : x'.symbol = a) : q = q' := by
  by_contra hne
  have := TranscendentalSyntax.two_le_countP (f := literalAt a) hne hq hq' (by simp [hx])
    (by simp [hx'])
  unfold countAt at h
  omega

namespace Configuration

/-- **The number of literals at `a` of a configuration**: that of any of its lists. -/
def literalCount (a : Sym) (E : Configuration Sym) : ℕ :=
  Quotient.liftOn E (countAt a) fun _ _ h => countAt_of_variant h

@[simp] theorem literalCount_mk (a : Sym) (L : Clause Sym) :
    (mk L).literalCount a = countAt a L := rfl

theorem literalCount_eq_countAt_out (a : Sym) (E : Configuration Sym) :
    E.literalCount a = countAt a (out E) := by
  conv_lhs => rw [← mk_out E]
  rfl

theorem literalCount_one (a : Sym) : (1 : Configuration Sym).literalCount a = 0 := rfl

/-- **The literals at `a` of a product are those of its factors.** -/
theorem literalCount_mul (a : Sym) (C D : Configuration Sym) :
    (C * D).literalCount a = C.literalCount a + D.literalCount a := by
  induction C using ind with | h L => ?_
  induction D using ind with | h L' => ?_
  rw [mk_mul_mk, literalCount_mk, literalCount_mk, literalCount_mk, mulRep, countAt,
    List.countP_append, ← countAt, ← countAt, countAt_map_rename]

theorem literalCount_prod {ι : Type*} (a : Sym) (b : Finset ι) (f : ι → Configuration Sym) :
    (∏ i ∈ b, f i).literalCount a = ∑ i ∈ b, (f i).literalCount a := by
  classical
  induction b using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, literalCount_one]
  | insert j b hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, literalCount_mul, ih]

omit [DecidableEq Sym] in
/-- The sign and symbol of a literal of the list of a configuration are among its heads. -/
theorem head_mem_heads {E : Configuration Sym} {x : Literal Sym}
    (hx : Item.literal x ∈ out E) : (x.sign, x.symbol) ∈ E.heads := by
  rw [← mk_out E, heads_mk]
  exact ⟨_, hx, rfl⟩

end Configuration

namespace AtOne

/-! ## The blocks of a switching cover the leaves -/

namespace Switching

/-- **Every leaf lies in a block.** -/
theorem exists_mem_blocks {a : Sym} :
    ∀ {F : Formula Sym} (w : Switching F), a ∈ F.leaves → ∃ b ∈ w.blocks, a ∈ b
  | _, leaf a', ha => ⟨{a'}, by rw [blocks_leaf]; exact Finset.mem_singleton_self _,
      by simpa [Formula.leaves] using ha⟩
  | _, tensor g h, ha => by
    simp only [Formula.leaves, Finset.mem_union] at ha
    rw [blocks_tensor]
    rcases ha with ha | ha
    · obtain ⟨b, hb, hab⟩ := exists_mem_blocks g ha
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨_, Finset.mem_insert_self _ _, Finset.mem_union_left _ hab⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_left _ hb), hab⟩
    · obtain ⟨b, hb, hab⟩ := exists_mem_blocks h ha
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨_, Finset.mem_insert_self _ _, Finset.mem_union_right _ hab⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right _ hb), hab⟩
  | _, left g h, ha => by
    simp only [Formula.leaves, Finset.mem_union] at ha
    rw [blocks_left]
    rcases ha with ha | ha
    · obtain ⟨b, hb, hab⟩ := exists_mem_blocks g ha
      exact ⟨b, Finset.mem_union_left _ hb, hab⟩
    · obtain ⟨b, hb, hab⟩ := exists_mem_blocks h ha
      exact ⟨b, Finset.mem_union_right _ hb, hab⟩
  | _, right g h, ha => by
    simp only [Formula.leaves, Finset.mem_union] at ha
    rw [blocks_right]
    rcases ha with ha | ha
    · obtain ⟨b, hb, hab⟩ := exists_mem_blocks g ha
      exact ⟨b, Finset.mem_union_left _ hb, hab⟩
    · obtain ⟨b, hb, hab⟩ := exists_mem_blocks h ha
      exact ⟨b, Finset.mem_union_right _ hb, hab⟩

omit [DecidableEq Sym] in
/-- The switching that keeps the left premise of every par. -/
def leftmost : (F : Formula Sym) → Switching F
  | .leaf a => .leaf a
  | .tensor G H => .tensor (leftmost G) (leftmost H)
  | .par G H => .left (leftmost G) (leftmost H)

end Switching

/-! ## The indices of `ρ + Σ_j τ_j` -/

section Indices

variable {J : Type u} {ρ : Series Sym} {τ : J → Series Sym}

omit [DecidableEq Sym] in
/-- The configuration of an index of `ρ + Σ_j τ_j`. -/
def indexConfiguration : CountIndex ρ τ → Configuration Sym :=
  Sum.elim (fun E => E.1) fun p => p.2.1

omit [DecidableEq Sym] in
theorem countProgramme_clause (i : CountIndex ρ τ) :
    (countProgramme ρ τ).clause i = Configuration.out (indexConfiguration i) := by
  rcases i with E | p <;> rfl

omit [DecidableEq Sym] in
theorem indexConfiguration_of_none {i : CountIndex ρ τ} (h : countLabel ρ τ i = none) :
    ρ (indexConfiguration i) ≠ 0 := by
  rcases i with ⟨E, hE⟩ | p
  · exact hE
  · simp [countLabel] at h

omit [DecidableEq Sym] in
theorem indexConfiguration_of_some {C : J → Configuration Sym}
    (hτ : ∀ j, τ j = Series.single (C j) 1) {i : CountIndex ρ τ} {j : J}
    (h : countLabel ρ τ i = some j) : indexConfiguration i = C j := by
  rcases i with E | ⟨j', E, hE⟩
  · simp [countLabel] at h
  · simp only [countLabel, Sum.elim_inr, Option.some.injEq] at h
    subst h
    rw [hτ] at hE
    exact (Series.single_apply_ne_zero_iff one_ne_zero).1 hE

end Indices

/-! ## Labels -/

section Labels

variable {I J : Type*} [DecidableEq J] {lab : I → Option J} {j : J}
  {δ : TranscendentalSyntax.Interaction I}

omit [DecidableEq Sym] in
/-- An instance with the label `j`, when there is one. -/
theorem exists_index_of_labelCount_pos (h : 0 < labelCount lab j δ) :
    ∃ (n : ℕ) (i : I), δ.instances[n]? = some i ∧ lab i = some j := by
  obtain ⟨i, hi, hij⟩ := List.countP_pos_iff.1 h
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hi
  exact ⟨n, i, hn, of_decide_eq_true hij⟩

omit [DecidableEq Sym] in
/-- With at most one instance with the label `j`, two instances with it are the same. -/
theorem eq_of_labelCount_le_one (h : labelCount lab j δ ≤ 1) {n n' : ℕ} {i i' : I}
    (hn : δ.instances[n]? = some i) (hi : lab i = some j) (hn' : δ.instances[n']? = some i')
    (hi' : lab i' = some j) : n = n' := by
  by_contra hne
  have := TranscendentalSyntax.two_le_countP (f := fun i => decide (lab i = some j)) hne hn hn'
    (decide_eq_true hi) (decide_eq_true hi')
  unfold labelCount at h
  omega

omit [DecidableEq Sym] in
theorem labelCount_pos_of_getElem? {n : ℕ} {i : I} (hn : δ.instances[n]? = some i)
    (hi : lab i = some j) : 0 < labelCount lab j δ :=
  List.countP_pos_iff.2 ⟨i, List.mem_of_getElem? hn, decide_eq_true hi⟩

end Labels

/-! ## One link at each leaf -/

section LeafLinks

variable {J : Type u} [DecidableEq J] {ρ : Series Sym} {τ : J → Series Sym}

/-- **The link at the leaf `a`** of an interaction of `ρ + Σ_j τ_j`: a link `l` with the end
`main` at the literal at `a` of an instance of some `τ_j`, with the sign `(s a).flip`, and the end
`point` at a literal at `a` of an instance of a clause of `ρ`, with the sign `s a`; every link
whose first end holds a literal at `a` is `l`. -/
structure LeafLink (ρ : Series Sym) (τ : J → Series Sym) (s : Sym → Sign)
    (δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)) (a : Sym) (l : Link)
    (main point : Occurrence) : Prop where
  mem : l ∈ δ.links
  ends : (main = l.1 ∧ point = l.2) ∨ (main = l.2 ∧ point = l.1)
  main_label : ∃ i j, δ.instances[main.inst]? = some i ∧ countLabel ρ τ i = some j
  main_literal : ∃ x, δ.literal (countProgramme ρ τ).clause main = some x ∧ x.symbol = a ∧
    x.sign = (s a).flip
  point_label : ∃ i, δ.instances[point.inst]? = some i ∧ countLabel ρ τ i = none
  point_literal : ∃ x, δ.literal (countProgramme ρ τ).clause point = some x ∧ x.symbol = a ∧
    x.sign = s a
  unique : ∀ l' ∈ δ.links, ∀ x, δ.literal (countProgramme ρ τ).clause l'.1 = some x →
    x.symbol = a → l' = l

variable {R : Set Sym} {s : Sym → Sign} {C : J → Configuration Sym}
  {δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}

omit [DecidableEq Sym] [DecidableEq J] in
/-- A literal of an instance of a clause of `ρ` lies on `R` with the sign `s`. -/
theorem literal_of_label_none (hρ : ρ.LiesOn (signedOn s R)) {o : Occurrence} {x : Literal Sym}
    (hx : δ.literal (countProgramme ρ τ).clause o = some x) {i : CountIndex ρ τ}
    (hi : δ.instances[o.inst]? = some i) (hl : countLabel ρ τ i = none) :
    x.symbol ∈ R ∧ x.sign = s x.symbol := by
  obtain ⟨i', hi', hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rw [hi, Option.some.injEq] at hi'
  subst hi'
  rw [countProgramme_clause] at hq
  have := hρ _ (indexConfiguration_of_none hl)
    (Configuration.head_mem_heads (List.mem_of_getElem? hq))
  exact ⟨this.1, this.2⟩

omit [DecidableEq J] in
/-- A literal of an instance of `τ_j` lies on `R` with the sign `(s ·).flip`, and `C_j` has a
literal at its symbol. -/
theorem literal_of_label_some (hτ : ∀ j, τ j = Series.single (C j) 1)
    (hC : ∀ j, (C j).heads ⊆ signedOn (flipSigns s) R) {o : Occurrence} {x : Literal Sym}
    (hx : δ.literal (countProgramme ρ τ).clause o = some x) {i : CountIndex ρ τ} {j : J}
    (hi : δ.instances[o.inst]? = some i) (hl : countLabel ρ τ i = some j) :
    x.symbol ∈ R ∧ x.sign = (s x.symbol).flip ∧ 0 < (C j).literalCount x.symbol ∧
      (Configuration.out (C j))[o.pos]? = some (Item.literal x) := by
  obtain ⟨i', hi', hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rw [hi, Option.some.injEq] at hi'
  subst hi'
  rw [countProgramme_clause, indexConfiguration_of_some hτ hl] at hq
  have := hC j (Configuration.head_mem_heads (List.mem_of_getElem? hq))
  refine ⟨this.1, this.2, ?_, hq⟩
  rw [Configuration.literalCount_eq_countAt_out]
  exact countAt_pos_of_getElem? hq rfl

omit [DecidableEq Sym] [DecidableEq J] in
/-- The two ends of a link hold literals with the same symbol and opposite signs. -/
theorem link_literals {P : CountIndex ρ τ → Clause Sym}
    (hδ : δ.Admissible P (· ∈ R)) {l : Link} (hl : l ∈ δ.links) :
    ∃ x y, δ.literal P l.1 = some x ∧ δ.literal P l.2 = some y ∧ x.symbol ∈ R ∧
      y.symbol = x.symbol ∧ y.sign = x.sign.flip := by
  obtain ⟨x, y, hx, hy, hA, hs, hf, -⟩ := hδ.complementary l hl
  exact ⟨x, y, hx, hy, hA, hf.symm, Sign.ne_iff_eq_flip.1 hs⟩

/-- **One link at each leaf** (the last sentence of step (a) of the proof of the theorem "Tight
types at F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6), for any series: let
`ρ` lie on `R` with the signs `s`, let each `τ_j` be one configuration `C_j` of the weight `1` on
`R` with the opposite signs, and let exactly one `C_j` have a literal at the leaf `a`, and only
one. Then an accepted interaction, closed on `R`, with one instance of each `τ_j` has a link at
`a` that joins the literal at `a` of the instance of that `C_j` to a literal at `a` of a clause
of `ρ`, and no other link at `a`. -/
theorem exists_leafLink (hρ : ρ.LiesOn (signedOn s R)) (hτ : ∀ j, τ j = Series.single (C j) 1)
    (hC : ∀ j, (C j).heads ⊆ signedOn (flipSigns s) R)
    (hone : ∀ a ∈ R, ∃ j, (C j).literalCount a = 1 ∧ ∀ j', j' ≠ j → (C j').literalCount a = 0)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j δ = 1) {a : Sym} (ha : a ∈ R) :
    ∃ l main point, LeafLink ρ τ s δ a l main point := by
  classical
  obtain ⟨j₀, hj₀, hj₀'⟩ := hone a ha
  -- the instance of `τ_{j₀}` and its literal at `a`
  obtain ⟨n₀, i₀, hn₀, hi₀⟩ := exists_index_of_labelCount_pos (lab := countLabel ρ τ)
    (j := j₀) (δ := δ) (by rw [h1]; exact Nat.one_pos)
  have hcnt : 0 < countAt a (Configuration.out (C j₀)) := by
    rw [← Configuration.literalCount_eq_countAt_out, hj₀]
    exact Nat.one_pos
  obtain ⟨q, x, hq, hxa⟩ := exists_getElem?_of_countAt_pos hcnt
  have hmain : δ.literal (countProgramme ρ τ).clause ⟨n₀, q⟩ = some x := by
    refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨i₀, hn₀, ?_⟩)
    rw [countProgramme_clause, indexConfiguration_of_some hτ hi₀]
    exact hq
  obtain ⟨-, hxs, -, -⟩ := literal_of_label_some hτ hC hmain hn₀ hi₀
  rw [hxa] at hxs
  -- any literal at `a` with the sign `(s a).flip` is that one
  have hflip : ∀ (o : Occurrence) (y : Literal Sym),
      δ.literal (countProgramme ρ τ).clause o = some y → y.symbol = a → y.sign = (s a).flip →
        o = ⟨n₀, q⟩ := by
    intro o y hy hya hys
    obtain ⟨i, hi, -⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hy)
    cases hl : countLabel ρ τ i with
    | none =>
      obtain ⟨-, hs⟩ := literal_of_label_none hρ hy hi hl
      rw [hya, hys] at hs
      exact absurd hs (Sign.flip_ne _)
    | some j =>
      obtain ⟨-, -, hpos, hpos'⟩ := literal_of_label_some hτ hC hy hi hl
      rw [hya] at hpos
      have hj : j = j₀ := by
        by_contra hne
        rw [hj₀' j hne] at hpos
        exact Nat.lt_irrefl _ hpos
      subst hj
      have hn : o.inst = n₀ := eq_of_labelCount_le_one (h1 j).le hi hl hn₀ hi₀
      have hqq : o.pos = q := eq_of_countAt_le_one
        (by rw [← Configuration.literalCount_eq_countAt_out, hj₀]) hpos' hya hq hxa
      exact Occurrence.eq_mk hn hqq
  -- the link at that literal
  obtain ⟨l, hl, hml⟩ := Interaction.mem_endpoints.1
    (hδ.complete ⟨n₀, q⟩ x hmain (show x.symbol ∈ R by rw [hxa]; exact ha))
  obtain ⟨y₁, y₂, h₁, h₂, -, hsym, hsgn⟩ := link_literals hδ.admissible hl
  -- the end with a literal of the sign `s a` is in an instance of a clause of `ρ`
  have hpoint : ∀ (o : Occurrence) (y : Literal Sym),
      δ.literal (countProgramme ρ τ).clause o = some y → y.symbol = a → y.sign = s a →
        ∃ i, δ.instances[o.inst]? = some i ∧ countLabel ρ τ i = none := by
    intro o y hy hya hys
    obtain ⟨i, hi, -⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hy)
    refine ⟨i, hi, ?_⟩
    cases hl : countLabel ρ τ i with
    | none => rfl
    | some j =>
      obtain ⟨-, hs, -, -⟩ := literal_of_label_some hτ hC hy hi hl
      rw [hya, hys] at hs
      exact absurd hs.symm (Sign.flip_ne _)
  have huniq : ∀ l' ∈ δ.links, ∀ y, δ.literal (countProgramme ρ τ).clause l'.1 = some y →
      y.symbol = a → l' = l := by
    intro l' hl' y hy hya
    obtain ⟨z₁, z₂, g₁, g₂, -, gsym, gsgn⟩ := link_literals hδ.admissible hl'
    rw [hy, Option.some.injEq] at g₁
    subst g₁
    have hend : (⟨n₀, q⟩ : Occurrence) = l'.1 ∨ (⟨n₀, q⟩ : Occurrence) = l'.2 := by
      by_cases hys : y.sign = s a
      · right
        refine (hflip _ z₂ g₂ (by rw [gsym, hya]) ?_).symm
        rw [gsgn, hys]
      · left
        exact (hflip _ y hy hya (Sign.ne_iff_eq_flip.1 (Ne.symm hys))).symm
    exact Interaction.link_eq_of_mem hδ.admissible.disjoint hl' hl hend hml
  rcases hml with hml | hml
  · -- the literal is the first end
    rw [← hml, hmain, Option.some.injEq] at h₁
    subst h₁
    refine ⟨l, ⟨n₀, q⟩, l.2, ⟨hl, Or.inl ⟨hml, rfl⟩, ⟨i₀, j₀, hn₀, hi₀⟩, ⟨_, hmain, hxa, hxs⟩,
      hpoint _ y₂ h₂ (by rw [hsym, hxa]) (by rw [hsgn, hxs, Sign.flip_flip]),
      ⟨y₂, h₂, by rw [hsym, hxa], by rw [hsgn, hxs, Sign.flip_flip]⟩, huniq⟩⟩
  · -- the literal is the second end
    rw [← hml, hmain, Option.some.injEq] at h₂
    subst h₂
    have hy₁a : y₁.symbol = a := by rw [← hsym, hxa]
    have hy₁s : y₁.sign = s a := by
      have h' : y₁.sign.flip = (s a).flip := by rw [← hsgn, hxs]
      have := congrArg Sign.flip h'
      rwa [Sign.flip_flip, Sign.flip_flip] at this
    exact ⟨l, ⟨n₀, q⟩, l.1, ⟨hl, Or.inr ⟨hml, rfl⟩, ⟨i₀, j₀, hn₀, hi₀⟩, ⟨_, hmain, hxa, hxs⟩,
      hpoint _ y₁ h₁ hy₁a hy₁s, ⟨y₁, h₁, hy₁a, hy₁s⟩, huniq⟩⟩

/-- **Exactly one link at each leaf.** -/
theorem existsUnique_link (hρ : ρ.LiesOn (signedOn s R))
    (hτ : ∀ j, τ j = Series.single (C j) 1) (hC : ∀ j, (C j).heads ⊆ signedOn (flipSigns s) R)
    (hone : ∀ a ∈ R, ∃ j, (C j).literalCount a = 1 ∧ ∀ j', j' ≠ j → (C j').literalCount a = 0)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j δ = 1) {a : Sym} (ha : a ∈ R) :
    ∃! l, l ∈ δ.links ∧ ∃ x, δ.literal (countProgramme ρ τ).clause l.1 = some x ∧ x.symbol = a := by
  obtain ⟨l, main, point, h⟩ := exists_leafLink hρ hτ hC hone hδ h1 ha
  obtain ⟨x, hx, hxa, -⟩ := h.main_literal
  obtain ⟨y, hy, hya, -⟩ := h.point_literal
  refine ⟨l, ⟨h.mem, ?_⟩, fun l' ⟨hl', z, hz, hza⟩ => h.unique l' hl' z hz hza⟩
  rcases h.ends with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact ⟨x, hx, hxa⟩
  · exact ⟨y, hy, hya⟩

namespace LeafLink

variable {a : Sym} {l : Link} {main point : Occurrence}

omit [DecidableEq Sym] [DecidableEq J] in
/-- Both ends of the link at `a` hold literals at `a`. -/
theorem literal_fst (h : LeafLink ρ τ s δ a l main point) :
    ∃ x, δ.literal (countProgramme ρ τ).clause l.1 = some x ∧ x.symbol = a := by
  obtain ⟨x, hx, hxa, -⟩ := h.main_literal
  obtain ⟨y, hy, hya, -⟩ := h.point_literal
  rcases h.ends with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact ⟨x, hx, hxa⟩
  · exact ⟨y, hy, hya⟩

omit [DecidableEq Sym] [DecidableEq J] in
/-- **Links at different leaves differ.** -/
theorem symbol_eq {a' : Sym} {l' : Link} {main' point' : Occurrence}
    (h : LeafLink ρ τ s δ a l main point) (h' : LeafLink ρ τ s δ a' l' main' point')
    (hl : l = l') : a = a' := by
  obtain ⟨x, hx, hxa⟩ := h.literal_fst
  obtain ⟨x', hx', hxa'⟩ := h'.literal_fst
  rw [hl, hx', Option.some.injEq] at hx
  rw [← hxa, ← hxa', hx]

omit [DecidableEq Sym] [DecidableEq J] in
/-- The main end of the link at `a` is not in an instance of a clause of `ρ`. -/
theorem main_label_ne_none (h : LeafLink ρ τ s δ a l main point) {i : CountIndex ρ τ}
    (hi : δ.instances[main.inst]? = some i) : countLabel ρ τ i ≠ none := by
  obtain ⟨i', j, hi', hj⟩ := h.main_label
  rw [hi, Option.some.injEq] at hi'
  rw [hi', hj]
  exact Option.some_ne_none j

omit [DecidableEq Sym] [DecidableEq J] in
/-- **Every literal at `a` of a clause of `ρ` in the interaction is the point end of the link at
`a`**: it is linked, by closedness, and only the link at `a` links it. -/
theorem eq_point (hρ : ρ.LiesOn (signedOn s R))
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h : LeafLink ρ τ s δ a l main point) {o : Occurrence} {x : Literal Sym}
    (hx : δ.literal (countProgramme ρ τ).clause o = some x) (hxa : x.symbol = a)
    {i : CountIndex ρ τ} (hi : δ.instances[o.inst]? = some i) (hl : countLabel ρ τ i = none) :
    o = point := by
  obtain ⟨hR, -⟩ := literal_of_label_none hρ hx hi hl
  obtain ⟨l', hl', hol⟩ := Interaction.mem_endpoints.1 (hδ.complete o x hx hR)
  obtain ⟨y₁, y₂, h₁, h₂, -, hsym, -⟩ := link_literals hδ.admissible hl'
  have hl'l : l' = l := by
    rcases hol with rfl | rfl
    · exact h.unique _ hl' x hx hxa
    · rw [hx, Option.some.injEq] at h₂
      subst h₂
      exact h.unique _ hl' y₁ h₁ (by rw [← hsym, hxa])
  subst hl'l
  have hmain : o ≠ main := by
    intro hom
    subst hom
    exact h.main_label_ne_none hi hl
  rcases h.ends with ⟨hm, hp⟩ | ⟨hm, hp⟩ <;> rcases hol with ho | ho
  · exact absurd (ho.trans hm.symm) hmain
  · exact ho.trans hp.symm
  · exact ho.trans hp.symm
  · exact absurd (ho.trans hm.symm) hmain

end LeafLink

end LeafLinks

/-! ## At the record focus -/

section RecordFocus

/-- A leaf part with one literal: the kinds `single` and `polarSingle`. -/
def LeafKind.IsSingle : LeafKind Sym → Prop
  | .single _ _ => True
  | .count _ _ => False
  | .polarSingle _ => True
  | .polarCount _ _ _ => False

variable {m : Sym} {s : Sym → Sign} {κ : Sym → LeafKind Sym}

omit [DecidableEq Sym] in
/-- A leaf part with one literal is one literal at the leaf, with the sign of the tests. -/
theorem kindMain_of_isSingle {a : Sym} (h : (κ a).IsSingle) :
    ∃ t, kindMain s κ a = Configuration.mk [.literal ⟨(s a).flip, a, t⟩] := by
  unfold kindMain
  cases hκ : κ a with
  | single t t' => exact ⟨t', rfl⟩
  | count c₀ c₁ => rw [hκ] at h; exact h.elim
  | polarSingle t => exact ⟨t, rfl⟩
  | polarCount c₀ c₁ k => rw [hκ] at h; exact h.elim

omit [DecidableEq Sym] in
/-- A leaf part with one literal has no auxiliary clauses. -/
theorem kindAux_of_isSingle {a : Sym} (h : (κ a).IsSingle) : kindAux s κ a = 0 := by
  unfold kindAux
  cases hκ : κ a with
  | single t t' => rfl
  | count c₀ c₁ => rw [hκ] at h; exact h.elim
  | polarSingle t => rfl
  | polarCount c₀ c₁ k => rfl

theorem literalCount_kindMain {a b : Sym} (h : (κ b).IsSingle) :
    (kindMain s κ b).literalCount a = if b = a then 1 else 0 := by
  obtain ⟨t, ht⟩ := kindMain_of_isSingle (s := s) h
  rw [ht, Configuration.literalCount_mk, countAt_singleton]

omit [DecidableEq Sym] in
theorem heads_kindMain {b : Sym} (h : (κ b).IsSingle) :
    (kindMain s κ b).heads = {((s b).flip, b)} := by
  obtain ⟨t, ht⟩ := kindMain_of_isSingle (s := s) h
  rw [ht, Configuration.heads_mk]
  ext p
  simp only [listHeads, List.mem_singleton, exists_eq_left, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  exact ⟨fun hp => (Option.some.inj hp).symm, fun hp => by rw [hp]; rfl⟩

variable {F : Formula Sym}

/-- With single leaf parts, `ρ` of step (a) is `u`. -/
theorem pointAndAux_of_isSingle (w : Switching F) (hF : F.DistinctLeaves)
    (hsingle : ∀ a ∈ F.leaves, (κ a).IsSingle) (u : Series Sym) :
    pointAndAux u (kindAux s κ) w.blocks = u := by
  have hwf := w.wellFormed hF
  rw [pointAndAux, Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun i hi =>
    kindAux_of_isSingle (hsingle i (hwf.subset b hb hi)), add_zero]

/-- The hypotheses of `exists_leafLink` at the record focus, with single leaf parts. -/
theorem mainClause_hypotheses (w : Switching F) (hF : F.DistinctLeaves)
    (hsingle : ∀ a ∈ F.leaves, (κ a).IsSingle) :
    (∀ j : w.blocks, (∏ i ∈ j.1, kindMain s κ i).heads ⊆ signedOn (flipSigns s) ↑F.leaves) ∧
    ∀ a ∈ (↑F.leaves : Set Sym), ∃ j : w.blocks, (∏ i ∈ j.1, kindMain s κ i).literalCount a = 1 ∧
      ∀ j', j' ≠ j → (∏ i ∈ j'.1, kindMain s κ i).literalCount a = 0 := by
  classical
  have hwf := w.wellFormed hF
  refine ⟨fun j => Configuration.heads_prod_subset _ _ fun i hi => ?_, fun a ha => ?_⟩
  · have hiF : i ∈ F.leaves := hwf.subset _ j.2 hi
    rw [heads_kindMain (hsingle i hiF), Set.singleton_subset_iff]
    exact ⟨hiF, rfl⟩
  · have haF : a ∈ F.leaves := ha
    have hcount : ∀ b ∈ w.blocks,
        (∏ i ∈ b, kindMain s κ i).literalCount a = if a ∈ b then 1 else 0 := by
      intro b hb
      rw [Configuration.literalCount_prod, Finset.sum_congr rfl fun i hi =>
        literalCount_kindMain (s := s) (a := a) (hsingle i (hwf.subset b hb hi)),
        Finset.sum_ite_eq' b a fun _ => 1]
    obtain ⟨b, hb, hab⟩ := Switching.exists_mem_blocks w haF
    refine ⟨⟨b, hb⟩, by rw [hcount b hb]; simp [hab], fun j' hj' => ?_⟩
    have hne : j'.1 ≠ b := fun h => hj' (Subtype.ext h)
    have haj : a ∉ j'.1 := fun haj =>
      Finset.disjoint_left.1 (hwf.disjoint _ j'.2 _ hb hne) haj hab
    rw [hcount j'.1 j'.2]
    simp [haj]

variable {n : Sym}

/-- **One link at each leaf at the record focus** (the last sentence of step (a) of the proof of
the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6): for
a point `u` of `F` in the types of the generated and polar leaves, with one literal in each leaf
part (kinds `single` and `polarSingle`) and a switching `w`, an accepted interaction of `u` with
the main clauses that contains a main clause has a link at each leaf joining the literal of the
main clause of its block to a literal of a clause of `u`, and no other link at that leaf. -/
theorem exists_leafLink_blockTests (hn : n ≠ m) (s : Sym → Sign) (w : Switching F)
    (hF : F.DistinctLeaves) (hκ : ∀ a ∈ F.leaves, (κ a).Valid)
    (hsingle : ∀ a ∈ F.leaves, (κ a).IsSingle) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (kindGenerators m s κ))
    {δ : TranscendentalSyntax.Interaction (CountIndex (pointAndAux u (kindAux s κ) w.blocks)
      fun j : w.blocks => mainClause (kindMain s κ) j.1)}
    (hδ : δ.Accepted (countProgramme (pointAndAux u (kindAux s κ) w.blocks)
      fun j : w.blocks => mainClause (kindMain s κ) j.1).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (hmain : ∃ j, labelCount (countLabel (pointAndAux u (kindAux s κ) w.blocks)
      fun j : w.blocks => mainClause (kindMain s κ) j.1) j δ ≠ 0)
    {a : Sym} (ha : a ∈ F.leaves) :
    ∃ l main point, LeafLink (pointAndAux u (kindAux s κ) w.blocks)
      (fun j : w.blocks => mainClause (kindMain s κ) j.1) s δ a l main point := by
  obtain ⟨K₀, -, -, h1, -⟩ := recordsCount_blockTests hn s w hF hκ hu
  have hρ : (pointAndAux u (kindAux s κ) w.blocks).LiesOn (signedOn s ↑F.leaves) := by
    rw [pointAndAux_of_isSingle w hF hsingle]
    exact Formula.liesOn_of_mem_points hu
  obtain ⟨hC, hone⟩ := mainClause_hypotheses (s := s) w hF hsingle
  exact exists_leafLink hρ (fun _ => rfl) hC hone hδ (h1 δ hδ hmain).2.1 ha

/-- **Exactly one link at each leaf at the record focus.** -/
theorem existsUnique_link_blockTests (hn : n ≠ m) (s : Sym → Sign) (w : Switching F)
    (hF : F.DistinctLeaves) (hκ : ∀ a ∈ F.leaves, (κ a).Valid)
    (hsingle : ∀ a ∈ F.leaves, (κ a).IsSingle) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (kindGenerators m s κ))
    {δ : TranscendentalSyntax.Interaction (CountIndex (pointAndAux u (kindAux s κ) w.blocks)
      fun j : w.blocks => mainClause (kindMain s κ) j.1)}
    (hδ : δ.Accepted (countProgramme (pointAndAux u (kindAux s κ) w.blocks)
      fun j : w.blocks => mainClause (kindMain s κ) j.1).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (hmain : ∃ j, labelCount (countLabel (pointAndAux u (kindAux s κ) w.blocks)
      fun j : w.blocks => mainClause (kindMain s κ) j.1) j δ ≠ 0)
    {a : Sym} (ha : a ∈ F.leaves) :
    ∃! l, l ∈ δ.links ∧ ∃ x, δ.literal (countProgramme (pointAndAux u (kindAux s κ) w.blocks)
      fun j : w.blocks => mainClause (kindMain s κ) j.1).clause l.1 = some x ∧ x.symbol = a := by
  obtain ⟨K₀, -, -, h1, -⟩ := recordsCount_blockTests hn s w hF hκ hu
  have hρ : (pointAndAux u (kindAux s κ) w.blocks).LiesOn (signedOn s ↑F.leaves) := by
    rw [pointAndAux_of_isSingle w hF hsingle]
    exact Formula.liesOn_of_mem_points hu
  obtain ⟨hC, hone⟩ := mainClause_hypotheses (s := s) w hF hsingle
  exact existsUnique_link hρ (fun _ => rfl) hC hone hδ (h1 δ hδ hmain).2.1 ha

end RecordFocus

end AtOne

end Contraction
