import TranscendentalSyntax.Interactions.FreshEnds
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Choices

/-!
# The interaction of a choice

Step (c) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6: "In the free interpretation all choices are accepted, as in step (c) of that
proof". "That proof" is the proof of Theorem 5.7(3) (LOG-052) in Paper III (Logic) at main
1bc4e5e9, whose step (c) reads: "a choice links every literal, and each of its equations binds a
variable of a block test that occurs once, so it is complete and solvable; and it is connected, as
its graph, with a vertex for each `J` and each block and an edge for each leaf, is the same for
every choice, and is the graph of an accepted interaction, which exists and is a choice."

* **The interaction of a choice** (`choiceSwap`, `choicePositions`, `choiceInteraction`): from an
  accepted interaction `Γ` made of a choice `c₀`, the clause of each part becomes the clause that
  `c` chooses for it, and each end of a link at a literal of that clause moves to the literal at
  the same leaf of the new clause (`literal_moveOccurrence_choiceIndex`); the main clauses stay.
  The links join the same instances, so the graph is that of `Γ`
  (`reaches_choiceInteraction_iff`), and the interaction is made of `c`
  (`isChoiceOf_choiceInteraction`).
* **It is accepted** (`accepted_choiceInteraction`), when the main clauses have fresh arguments:
  every link joins a main clause to a clause of `ρ` (`link_sides`), whose literals keep their
  leaves and signs when they move (`literal_moveOccurrence`), so the links join complementary
  literals; no occurrence is in two links; each equation binds the variable of a literal of a
  main clause, which occurs once, so the interaction is solvable (the core's
  `Interaction.solvable_of_freshEnds`); every literal at a leaf is the moved end of the link of
  `Γ` at that leaf of the clause it replaces, so it is linked; and it is connected, as `Γ` is.
* **Every choice is accepted, and `∏_J ω_J = 1`** (`acceptedChoice_of_fresh`,
  `prod_partWeight_of_fresh`): with fresh arguments and an accepted interaction with a main
  clause, every choice is accepted; when the classes with a main clause weigh `1`, which is step
  (a), the choices weigh `1` in all, and that is `∏_J ω_J`.

Package declarations used: `Choice`, `choiceIndex`, `choiceIndex_injective`, `leafSet_choice`,
`IsChoiceOf`, `AcceptedChoice`, `ChoiceHypotheses`, `exists_isChoiceOf`,
`exists_literal_of_mem_leafSet`, `tsum_choiceWeight`, `tsum_classWeight_eq` (from `Choices`);
`literalAt`, `literalAt_eq_true`, `countAt`, `countAt_pos_of_getElem?`, `eq_of_countAt_le_one`,
`exists_leafLink`, `LeafLink.eq_point`, `literal_of_label_none`, `link_literals` (from
`LeafLinks`); `literalSymbol`, `literalSymbol_eq_some`, `Configuration.FreshArguments`,
`FreshArguments.var`, `FreshArguments.absent` (from `LeafPartition`);
`Configuration.literalCount_eq_countAt_out`, `Series.single_apply_ne_zero_iff`. Core
declarations used: `Interaction.movePositions`, `Interaction.moveOccurrence`,
`Interaction.moveOccurrence_of_some`, `Interaction.moveOccurrence_inst`,
`Interaction.endpoints_movePositions`, `Interaction.reaches_movePositions_iff`,
`Interaction.reindex`, `Interaction.reaches_iff_of_links`, `Interaction.solvable_of_freshEnds`,
`Interaction.mem_endpoints`, `Interaction.literal_eq_some`, `Interaction.item_eq_some`,
`Occurrence.eq_mk`, `Term.subst_var`, `Term.subst_id`.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u

variable {Sym : Type u} [DecidableEq Sym]

namespace AtOne

/-- In a list with a literal at `a`, the position `findIdx (literalAt a)` holds a literal at
`a`. -/
theorem getElem?_findIdx_literalAt {L : Clause Sym} {a : Sym} (h : 0 < countAt a L) :
    ∃ x : Literal Sym, L[L.findIdx (literalAt a)]? = some (Item.literal x) ∧ x.symbol = a := by
  obtain ⟨y, hy, hya⟩ := List.countP_pos_iff.1 h
  have hlt : L.findIdx (literalAt a) < L.length := List.findIdx_lt_length_of_exists ⟨y, hy, hya⟩
  obtain ⟨x, hx, hxa⟩ := literalAt_eq_true.1 (List.findIdx_getElem (w := hlt))
  exact ⟨x, by rw [List.getElem?_eq_getElem hlt, hx], hxa⟩

section ChoiceInteraction

variable {J : Type u} {ρ : Series Sym} {τ : J → Series Sym}

open Classical in
/-- **The indices of a choice `c`**: a clause of `ρ` whose leaves form a part becomes the clause
that `c` chooses for that part; the main clauses stay. -/
noncomputable def choiceSwap (c : Choice ρ) : CountIndex ρ τ → CountIndex ρ τ
  | Sum.inl E => if h : IsPart ρ E.1.leafSet then choiceIndex c ⟨E.1.leafSet, h⟩ else Sum.inl E
  | Sum.inr p => Sum.inr p

theorem choiceSwap_choiceIndex (c c₀ : Choice ρ) (K : Parts ρ) :
    choiceSwap (τ := τ) c (choiceIndex c₀ K) = choiceIndex c K := by
  have h : IsPart ρ (c₀ K).1.leafSet := by rw [leafSet_choice]; exact K.2
  rw [choiceIndex, choiceSwap, dite_eq_left h]
  congr 1
  exact Subtype.ext (leafSet_choice c₀ K)

@[simp] theorem choiceSwap_inr (c : Choice ρ) (p : Σ j, {E : Configuration Sym // τ j E ≠ 0}) :
    choiceSwap (τ := τ) c (Sum.inr p) = Sum.inr p :=
  rfl

/-- **The positions of a choice `c`**: in a clause of `ρ`, a literal at a leaf `a` moves to the
first position of a literal at `a` in the clause put in its place; the other positions, and the
positions of the main clauses, stay. -/
noncomputable def choicePositions (c : Choice ρ) : CountIndex ρ τ → ℕ → ℕ
  | Sum.inl E, p => ((literalSymbol (Configuration.out E.1) p).map fun a =>
      ((countProgramme ρ τ).clause (choiceSwap c (Sum.inl E))).findIdx (literalAt a)).getD p
  | Sum.inr _, p => p

/-- **The interaction of a choice `c`**, built from an accepted interaction `Γ` made of a choice:
the instances of `Γ` with their indices changed by `choiceSwap c`, and the links of `Γ` with their
ends moved by `choicePositions c`. It has the graph of `Γ`. -/
noncomputable def choiceInteraction (Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ))
    (c : Choice ρ) : TranscendentalSyntax.Interaction (CountIndex ρ τ) :=
  (Γ.movePositions (choicePositions c)).reindex (choiceSwap c)

variable {Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}

theorem choiceInteraction_instances (c : Choice ρ) :
    (choiceInteraction Γ c).instances = Γ.instances.map (choiceSwap c) :=
  rfl

theorem choiceInteraction_links (c : Choice ρ) :
    (choiceInteraction Γ c).links = Γ.links.map fun l =>
      (Γ.moveOccurrence (choicePositions c) l.1, Γ.moveOccurrence (choicePositions c) l.2) :=
  rfl

theorem choiceInteraction_endpoints (c : Choice ρ) :
    (choiceInteraction Γ c).endpoints = Γ.endpoints.map (Γ.moveOccurrence (choicePositions c)) :=
  Interaction.endpoints_movePositions _ _

theorem reaches_choiceInteraction_iff (c : Choice ρ) {n m : ℕ} :
    (choiceInteraction Γ c).Reaches n m ↔ Γ.Reaches n m :=
  (Interaction.reaches_iff_of_links (δ := choiceInteraction Γ c)
    (δ' := Γ.movePositions (choicePositions c)) rfl).trans
    (Interaction.reaches_movePositions_iff _ _)

theorem literal_choiceInteraction (c : Choice ρ) {n : ℕ} {i : CountIndex ρ τ}
    (hn : Γ.instances[n]? = some i) (p : ℕ) :
    (choiceInteraction Γ c).literal (countProgramme ρ τ).clause ⟨n, p⟩ =
      ((countProgramme ρ τ).clause (choiceSwap c i))[p]?.bind Item.literal? := by
  simp [Interaction.literal, Interaction.item, choiceInteraction, hn]

omit [DecidableEq Sym] in
theorem literal_eq_of_getElem? {n : ℕ} {i : CountIndex ρ τ} (hn : Γ.instances[n]? = some i)
    (p : ℕ) : Γ.literal (countProgramme ρ τ).clause ⟨n, p⟩ =
      ((countProgramme ρ τ).clause i)[p]?.bind Item.literal? := by
  simp [Interaction.literal, Interaction.item, hn]

/-- The literals of the main clauses stay. -/
theorem literal_choiceInteraction_inr (c : Choice ρ) {o : Occurrence}
    {p : Σ j, {E : Configuration Sym // τ j E ≠ 0}} (hn : Γ.instances[o.inst]? = some (Sum.inr p)) :
    (choiceInteraction Γ c).literal (countProgramme ρ τ).clause o =
      Γ.literal (countProgramme ρ τ).clause o := by
  have h₁ := literal_choiceInteraction c hn o.pos
  have h₂ := literal_eq_of_getElem? hn o.pos
  rw [choiceSwap_inr] at h₁
  exact h₁.trans h₂.symm

/-- The occurrences of the main clauses stay. -/
theorem moveOccurrence_inr (c : Choice ρ) {o : Occurrence}
    {p : Σ j, {E : Configuration Sym // τ j E ≠ 0}} (hn : Γ.instances[o.inst]? = some (Sum.inr p)) :
    Γ.moveOccurrence (choicePositions c) o = o := by
  rw [Interaction.moveOccurrence_of_some hn]
  rfl

/-- **A literal at `a` of the clause of a part moves to a literal at `a` of the chosen clause.** -/
theorem literal_moveOccurrence_choiceIndex (c c₀ : Choice ρ) {K : Parts ρ} {o : Occurrence}
    (hn : Γ.instances[o.inst]? = some (choiceIndex c₀ K)) {x : Literal Sym}
    (hx : Γ.literal (countProgramme ρ τ).clause o = some x) :
    ∃ y, (choiceInteraction Γ c).literal (countProgramme ρ τ).clause
        (Γ.moveOccurrence (choicePositions c) o) = some y ∧ y.symbol = x.symbol := by
  obtain ⟨i, hi, hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rw [hn, Option.some.injEq] at hi
  subst hi
  have hq' : (Configuration.out (c₀ K).1)[o.pos]? = some (Item.literal x) := hq
  have hsym : literalSymbol (Configuration.out (c₀ K).1) o.pos = some x.symbol :=
    literalSymbol_eq_some.2 ⟨x, hq', rfl⟩
  have hmem : 0 < countAt x.symbol (Configuration.out (c K).1) := by
    rw [← Configuration.literalCount_eq_countAt_out]
    show x.symbol ∈ (c K).1.leafSet
    rw [leafSet_choice, ← leafSet_choice c₀ K]
    show 0 < (c₀ K).1.literalCount x.symbol
    rw [Configuration.literalCount_eq_countAt_out]
    exact countAt_pos_of_getElem? hq' rfl
  obtain ⟨y, hy, hya⟩ := getElem?_findIdx_literalAt hmem
  refine ⟨y, ?_, hya⟩
  have hpos : choicePositions (τ := τ) c (choiceIndex c₀ K) o.pos =
      (Configuration.out (c K).1).findIdx (literalAt x.symbol) := by
    show ((literalSymbol (Configuration.out (c₀ K).1) o.pos).map fun a =>
      ((countProgramme ρ τ).clause (choiceSwap c (choiceIndex c₀ K))).findIdx
        (literalAt a)).getD o.pos = _
    rw [hsym, choiceSwap_choiceIndex]
    rfl
  rw [Interaction.moveOccurrence_of_some hn, hpos, literal_choiceInteraction c hn,
    choiceSwap_choiceIndex]
  show ((Configuration.out (c K).1)[_]?).bind Item.literal? = some y
  rw [hy]
  rfl

/-- **The interaction of a choice `c` is made of `c`.** -/
theorem isChoiceOf_choiceInteraction {c₀ : Choice ρ} (hc₀ : IsChoiceOf Γ c₀) (c : Choice ρ) :
    IsChoiceOf (choiceInteraction Γ c) c := by
  refine ⟨?_, fun i => ?_⟩
  · rw [choiceInteraction_instances]
    refine hc₀.1.map_on fun i hi i' hi' he => ?_
    rcases (hc₀.2 i).1 hi with hr | ⟨K, rfl⟩ <;> rcases (hc₀.2 i').1 hi' with hr' | ⟨K', rfl⟩
    · rcases i with E | p
      · simp at hr
      rcases i' with E' | p'
      · simp at hr'
      simpa using he
    · rcases i with E | p
      · simp at hr
      rw [choiceSwap_inr, choiceSwap_choiceIndex] at he
      simp [choiceIndex] at he
    · rcases i' with E' | p'
      · simp at hr'
      rw [choiceSwap_inr, choiceSwap_choiceIndex] at he
      simp [choiceIndex] at he
    · rw [choiceSwap_choiceIndex, choiceSwap_choiceIndex] at he
      rw [choiceIndex_injective c he]
  · rw [choiceInteraction_instances, List.mem_map]
    constructor
    · rintro ⟨i₀, hi₀, rfl⟩
      rcases (hc₀.2 i₀).1 hi₀ with hr | ⟨K, rfl⟩
      · rcases i₀ with E | p
        · simp at hr
        · exact Or.inl rfl
      · exact Or.inr ⟨K, choiceSwap_choiceIndex c c₀ K⟩
    · rintro (hr | ⟨K, rfl⟩)
      · rcases i with E | p
        · simp at hr
        · exact ⟨Sum.inr p, (hc₀.2 _).2 (Or.inl rfl), rfl⟩
      · exact ⟨choiceIndex c₀ K, (hc₀.2 _).2 (Or.inr ⟨K, rfl⟩), choiceSwap_choiceIndex c c₀ K⟩

/-! ## The interaction of a choice is accepted -/

variable [DecidableEq J] {R : Set Sym} {s : Sym → Sign} {C : J → Configuration Sym}

omit [DecidableEq J] in
/-- An instance of an interaction made of a choice is a main clause or a chosen clause. -/
theorem IsChoiceOf.index_cases {c₀ : Choice ρ} (hc₀ : IsChoiceOf Γ c₀) {n : ℕ}
    {i : CountIndex ρ τ} (hn : Γ.instances[n]? = some i) :
    (∃ p, i = Sum.inr p) ∨ ∃ K, i = choiceIndex c₀ K := by
  rcases (hc₀.2 i).1 (List.mem_of_getElem? hn) with h | h
  · rcases i with E | p
    · simp at h
    · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr h

omit [DecidableEq Sym] [DecidableEq J] in
/-- An end of a link holds a literal. -/
theorem literal_of_mem_endpoints {P : CountIndex ρ τ → Clause Sym}
    (hΓ : Γ.Admissible P (· ∈ R)) {o : Occurrence} (ho : o ∈ Γ.endpoints) :
    ∃ x, Γ.literal P o = some x := by
  obtain ⟨l, hl, ho⟩ := Interaction.mem_endpoints.1 ho
  obtain ⟨x, y, hx, hy, -⟩ := hΓ.complementary l hl
  rcases ho with rfl | rfl
  · exact ⟨x, hx⟩
  · exact ⟨y, hy⟩

/-- **A literal keeps its leaf and its sign when it moves**: a literal of a main clause stays,
and a literal of a clause of a part moves to a literal at its leaf of the chosen clause, with the
sign of the leaf. -/
theorem literal_moveOccurrence (hD : ChoiceHypotheses ρ τ R s C) {c₀ : Choice ρ}
    (hc₀ : IsChoiceOf Γ c₀) (c : Choice ρ) {o : Occurrence} {x : Literal Sym}
    (hx : Γ.literal (countProgramme ρ τ).clause o = some x) :
    ∃ y, (choiceInteraction Γ c).literal (countProgramme ρ τ).clause
        (Γ.moveOccurrence (choicePositions c) o) = some y ∧ y.symbol = x.symbol ∧
      y.sign = x.sign := by
  obtain ⟨i, hi, -⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rcases hc₀.index_cases hi with ⟨p, rfl⟩ | ⟨K, rfl⟩
  · refine ⟨x, ?_, rfl, rfl⟩
    rw [moveOccurrence_inr c hi, literal_choiceInteraction_inr c hi, hx]
  · obtain ⟨y, hy, hya⟩ := literal_moveOccurrence_choiceIndex c c₀ hi hx
    refine ⟨y, hy, hya, ?_⟩
    have hi' : (choiceInteraction Γ c).instances[(Γ.moveOccurrence (choicePositions c) o).inst]? =
        some (choiceIndex c K) := by
      rw [Interaction.moveOccurrence_inst, choiceInteraction_instances, List.getElem?_map, hi,
        Option.map_some, choiceSwap_choiceIndex]
    rw [(literal_of_label_none hD.liesOn hy hi' rfl).2,
      (literal_of_label_none hD.liesOn hx hi rfl).2, hya]

/-- The arguments of the literals of the main clauses are variables. -/
theorem arg_var_of_inr (hD : ChoiceHypotheses ρ τ R s C) (hfresh : ∀ j, (C j).FreshArguments)
    {o : Occurrence} {p : Σ j, {E : Configuration Sym // τ j E ≠ 0}}
    (hp : Γ.instances[o.inst]? = some (Sum.inr p)) {x : Literal Sym}
    (hx : Γ.literal (countProgramme ρ τ).clause o = some x) : ∃ w, x.arg = .var w := by
  obtain ⟨i, hi, hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rw [hp, Option.some.injEq] at hi
  subst hi
  obtain ⟨j, E, hE⟩ := p
  have hE' := hE
  rw [hD.single] at hE'
  have hEC : E = C j := (Series.single_apply_ne_zero_iff one_ne_zero).1 hE'
  have hq' : (Configuration.out (C j))[o.pos]? = some (Item.literal x) := by
    rw [← hEC]
    exact hq
  exact Contraction.FreshArguments.var (hfresh j) hq'

/-- **Every link joins a main clause to a clause of `ρ`.** -/
theorem link_sides (hD : ChoiceHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j Γ = 1) {l : Link} (hl : l ∈ Γ.links) :
    ((∃ p, Γ.instances[l.1.inst]? = some (Sum.inr p)) ∧
        ¬ ∃ p, Γ.instances[l.2.inst]? = some (Sum.inr p)) ∨
      ((∃ p, Γ.instances[l.2.inst]? = some (Sum.inr p)) ∧
        ¬ ∃ p, Γ.instances[l.1.inst]? = some (Sum.inr p)) := by
  obtain ⟨x, y, hx, hy, hxR, -⟩ := link_literals hΓ.admissible hl
  obtain ⟨l', main, point, h⟩ := exists_leafLink hD.liesOn hD.single hD.heads hD.one hΓ h1 hxR
  have hll := h.unique l hl x hx rfl
  subst hll
  obtain ⟨i, j, hi, hj⟩ := h.main_label
  obtain ⟨hj', he⟩ := hD.eq_inr hj
  rw [he] at hi
  obtain ⟨i', hi', hl'⟩ := h.point_label
  have hnot : ¬ ∃ p, Γ.instances[point.inst]? = some (Sum.inr p) := by
    rintro ⟨p, hp⟩
    rw [hi', Option.some.injEq] at hp
    rw [hp] at hl'
    simp [countLabel] at hl'
  rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨⟨_, hi⟩, hnot⟩
  · exact Or.inr ⟨⟨_, hi⟩, hnot⟩

/-- **The interaction of a choice is accepted** (step (c) of the proof of Theorem 5.7(3): "a
choice links every literal, and each of its equations binds a variable of a block test that occurs
once, so it is complete and solvable; and it is connected, as its graph ... is the same for every
choice, and is the graph of an accepted interaction"): when the main clauses have fresh arguments,
the interaction of any choice, built from an accepted interaction `Γ` made of a choice, is
accepted. -/
theorem accepted_choiceInteraction (hD : ChoiceHypotheses ρ τ R s C)
    (hfresh : ∀ j, (C j).FreshArguments)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j Γ = 1) {c₀ : Choice ρ} (hc₀ : IsChoiceOf Γ c₀)
    (c : Choice ρ) :
    (choiceInteraction Γ c).Accepted (countProgramme ρ τ).clause (· ∈ R) .closed := by
  classical
  -- no occurrence is in two moved links
  have hdisj : (choiceInteraction Γ c).endpoints.Nodup := by
    rw [choiceInteraction_endpoints]
    refine hΓ.admissible.disjoint.map_on fun o ho o' ho' he => ?_
    have hinst : o.inst = o'.inst := by
      have := congrArg Occurrence.inst he
      simpa using this
    obtain ⟨x, hx⟩ := literal_of_mem_endpoints hΓ.admissible ho
    obtain ⟨x', hx'⟩ := literal_of_mem_endpoints hΓ.admissible ho'
    obtain ⟨i, hi, -⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
    have hi' : Γ.instances[o'.inst]? = some i := by rw [← hinst]; exact hi
    rcases hc₀.index_cases hi with ⟨p, rfl⟩ | ⟨K, rfl⟩
    · rw [moveOccurrence_inr c hi, moveOccurrence_inr c hi'] at he
      exact he
    · obtain ⟨y, hy, hys, -⟩ := literal_moveOccurrence hD hc₀ c hx
      obtain ⟨y', hy', hys', -⟩ := literal_moveOccurrence hD hc₀ c hx'
      rw [he, hy', Option.some.injEq] at hy
      have hsym : x'.symbol = x.symbol := by rw [← hys, ← hys', hy]
      have hR := (literal_of_label_none hD.liesOn hx hi rfl).1
      obtain ⟨l, main, point, h⟩ := exists_leafLink hD.liesOn hD.single hD.heads hD.one hΓ h1 hR
      exact (h.eq_point hD.liesOn hΓ hx rfl hi rfl).trans
        (h.eq_point hD.liesOn hΓ hx' hsym hi' rfl).symm
  refine ⟨⟨fun h => hΓ.admissible.nonempty (List.map_eq_nil_iff.1 h), ?_, hdisj, ?_⟩, ?_, ?_⟩
  · -- the moved links join complementary literals: one end is a main clause, whose literal has a
    -- variable as its argument
    intro l' hl'
    rw [choiceInteraction_links] at hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨x₁, x₂, h₁, h₂, hR, hs, hsym, -⟩ := hΓ.admissible.complementary l hl
    obtain ⟨y₁, hy₁, hs₁, hg₁⟩ := literal_moveOccurrence hD hc₀ c h₁
    obtain ⟨y₂, hy₂, hs₂, hg₂⟩ := literal_moveOccurrence hD hc₀ c h₂
    refine ⟨y₁, y₂, hy₁, hy₂, by rw [hs₁]; exact hR, by rw [hg₁, hg₂]; exact hs,
      by rw [hs₁, hs₂]; exact hsym, ?_⟩
    rcases link_sides hD hΓ h1 hl with ⟨⟨p, hp⟩, -⟩ | ⟨⟨p, hp⟩, -⟩
    · have hy₁' : y₁ = x₁ := by
        rw [moveOccurrence_inr c hp, literal_choiceInteraction_inr c hp, h₁,
          Option.some.injEq] at hy₁
        exact hy₁.symm
      obtain ⟨w, hw⟩ := arg_var_of_inr hD hfresh hp h₁
      refine ⟨fun _ => y₂.arg, Term.var, ?_⟩
      rw [hy₁', hw, Term.subst_var, Term.subst_id]
    · have hy₂' : y₂ = x₂ := by
        rw [moveOccurrence_inr c hp, literal_choiceInteraction_inr c hp, h₂,
          Option.some.injEq] at hy₂
        exact hy₂.symm
      obtain ⟨w, hw⟩ := arg_var_of_inr hD hfresh hp h₂
      refine ⟨Term.var, fun _ => y₁.arg, ?_⟩
      rw [hy₂', hw, Term.subst_var, Term.subst_id]
  · -- the graph is that of `Γ`
    intro n hn
    rw [choiceInteraction_instances, List.length_map] at hn
    exact (reaches_choiceInteraction_iff c).2 (hΓ.admissible.connected n hn)
  · -- each equation binds the variable of a literal of a main clause, which occurs once
    refine Interaction.solvable_of_freshEnds (fun n => ∃ p, Γ.instances[n]? = some (Sum.inr p))
      hdisj ?_ ?_
    · intro l' hl'
      rw [choiceInteraction_links] at hl'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
      simpa using link_sides hD hΓ h1 hl
    · rintro n ⟨p, hp⟩ i hi q a hq
      have hi' : i = Sum.inr p := by
        rw [choiceInteraction_instances, List.getElem?_map, hp] at hi
        exact (Option.some.inj hi).symm
      subst hi'
      obtain ⟨j, E, hE⟩ := p
      have hE' := hE
      rw [hD.single] at hE'
      have hEC : E = C j := (Series.single_apply_ne_zero_iff one_ne_zero).1 hE'
      have hq' : (Configuration.out (C j))[q]? = some (Item.literal a) := by
        rw [← hEC]
        exact hq
      obtain ⟨w, hw⟩ := Contraction.FreshArguments.var (hfresh j) hq'
      refine ⟨w, hw, fun q' b hb hne => ?_⟩
      have hb' : (Configuration.out (C j))[q']? = some (Item.literal b) := by
        rw [← hEC]
        exact hb
      obtain ⟨w', hw', hab⟩ := Contraction.FreshArguments.absent (hfresh j) hq' hb' hne
      rw [hw] at hw'
      cases hw'
      exact hab
  · -- every literal at a leaf is linked
    intro o x hx hxR
    rw [choiceInteraction_endpoints]
    obtain ⟨i', hi', hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
    rw [choiceInteraction_instances, List.getElem?_map] at hi'
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hi'
    rcases hc₀.index_cases hi with ⟨p, rfl⟩ | ⟨K, rfl⟩
    · have hxΓ : Γ.literal (countProgramme ρ τ).clause o = some x := by
        rw [← literal_choiceInteraction_inr c hi]
        exact hx
      exact List.mem_map.2 ⟨o, hΓ.complete o x hxΓ hxR, moveOccurrence_inr c hi⟩
    · rw [choiceSwap_choiceIndex] at hq
      have hq' : (Configuration.out (c K).1)[o.pos]? = some (Item.literal x) := hq
      have ha : x.symbol ∈ (c₀ K).1.leafSet := by
        rw [leafSet_choice, ← leafSet_choice c K]
        show 0 < (c K).1.literalCount x.symbol
        rw [Configuration.literalCount_eq_countAt_out]
        exact countAt_pos_of_getElem? hq' rfl
      obtain ⟨q₀, x₀, hx₀, hx₀a⟩ :=
        exists_literal_of_mem_leafSet (E := (c₀ K).1) (hE := (c₀ K).2.1) hi ha
      have hmem₀ := hΓ.complete ⟨o.inst, q₀⟩ x₀ hx₀ (show x₀.symbol ∈ R by rw [hx₀a]; exact hxR)
      refine List.mem_map.2 ⟨⟨o.inst, q₀⟩, hmem₀, ?_⟩
      obtain ⟨y, hy, hya⟩ := literal_moveOccurrence_choiceIndex c c₀ (o := ⟨o.inst, q₀⟩) hi hx₀
      obtain ⟨i₂, hi₂, hq₂⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hy)
      rw [Interaction.moveOccurrence_inst, choiceInteraction_instances, List.getElem?_map, hi,
        Option.map_some, choiceSwap_choiceIndex, Option.some.injEq] at hi₂
      subst hi₂
      have hq₃ : (Configuration.out (c K).1)[(Γ.moveOccurrence (choicePositions c)
          ⟨o.inst, q₀⟩).pos]? = some (Item.literal y) := hq₂
      have hle : countAt x.symbol (Configuration.out (c K).1) ≤ 1 := by
        rw [← Configuration.literalCount_eq_countAt_out]
        exact hD.atMostOne _ (c K).2.1 _
      have hpos := eq_of_countAt_le_one hle hq₃ (by rw [hya, hx₀a]) hq' rfl
      exact Occurrence.eq_mk (Interaction.moveOccurrence_inst _ _ _) hpos

/-! ## Every choice is accepted, and the weights of the parts multiply to `1` -/

/-- **With main clauses with fresh arguments, every choice is accepted** (step (c): "In the free
interpretation all choices are accepted, as in step (c) of that proof"). -/
theorem acceptedChoice_of_fresh (hD : ChoiceHypotheses ρ τ R s C)
    (hfresh : ∀ j, (C j).FreshArguments)
    (hΓ : ∃ Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
      Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed ∧
        ∃ j, labelCount (countLabel ρ τ) j Γ ≠ 0) (c : Choice ρ) :
    AcceptedChoice τ R c := by
  obtain ⟨Γ, hΓ, hmain⟩ := hΓ
  obtain ⟨c₀, hc₀⟩ := exists_isChoiceOf hD hΓ hmain
  exact ⟨choiceInteraction Γ c,
    accepted_choiceInteraction hD hfresh hΓ (hD.stepA Γ hΓ hmain) hc₀ c,
    isChoiceOf_choiceInteraction hc₀ c⟩

/-- **The weights of the parts multiply to `1`** (step (c): "their weights add up to `∏_J ω_J`,
which is therefore `1`, by (a)"): with main clauses with fresh arguments, when the classes with a
main clause have the total weight `1`, all the choices are accepted, so they have the total weight
`1`, which is `∏_J ω_J`. -/
theorem prod_partWeight_of_fresh [Fintype (Parts ρ)] [Nonempty J]
    (hD : ChoiceHypotheses ρ τ R s C) (hfresh : ∀ j, (C j).FreshArguments)
    (hΓ : ∃ Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
      Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed ∧
        ∃ j, labelCount (countLabel ρ τ) j Γ ≠ 0)
    (hw : ∑' κ : {κ : Execution (countProgramme ρ τ).clause (· ∈ R) .closed //
        ∃ j, labelCount (countLabel ρ τ) j
          (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ) ≠ 0},
      (countProgramme ρ τ).classWeight R κ = 1) :
    ∏ K : Parts ρ, partWeight ρ K.1 = 1 := by
  rw [← tsum_choiceWeight, ← hw, tsum_classWeight_eq hD]
  exact ((Equiv.subtypeUnivEquiv (acceptedChoice_of_fresh hD hfresh hΓ)).tsum_eq
    (choiceWeight ρ)).symm

end ChoiceInteraction

end AtOne

end Contraction
