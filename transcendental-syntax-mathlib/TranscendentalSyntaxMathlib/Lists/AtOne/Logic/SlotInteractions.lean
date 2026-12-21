import TranscendentalSyntax.Execution.Caps
import TranscendentalSyntax.Interactions.FromRoles
import TranscendentalSyntax.Interactions.GroundEnds
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.PartWeights

/-!
# The interaction of valid data, and the converse in step (f)

Step (f) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6 (label `proofs:thm:rec-tight`), counts the accepted interactions by their
data: "Conversely, a choice of the clauses and of a partition `S_1, …, S_n` of `{1, …, k}` into
possibly empty sets gives an interaction that is complete; it is connected, as its `n` instances
with the set of leaves `J` all meet the main clause at `j`, and merging them leaves the graph of
the blocks and the sets of the partition, as in an accepted interaction with `n = 1`; it is
solvable when each clause satisfies the equations of its place; and it has no automorphism but
the identity." With the classification (`one_le_tsum_slotWeight_countPoint`, module `Slots`),
this gives `∏_{J' ≠ J} A_{J'} · T(n) = 1`. This module proves the converse for any counts of the
shapes at the leaves with the sign `-`, in the form `Σ_hit ∏_r W(hit⁻¹(r); e_r) ≤ 1`, so that the
sum is `1` (`tsum_slotWeight_countPoint`).

* **The interaction of the data** (`dataInteraction`, `SlotData.interaction`): its roles are the
  main clause of each block, the clause at each slot, and the auxiliary clause at each leaf `a`
  with the sign `+` of the clause at a slot that the data do not send `a` to (`dataRoles`); its
  links join each literal of the clause at a slot to the literal of the slot, to the literal of a
  main clause when the data send its leaf to the slot, and to the auxiliary clause otherwise
  (`partner`, `dataLinks`). It is built with `Interaction.ofRoles`.
* **It is accepted once connected** (`SlotHypotheses.accepted_dataInteraction`): the links join
  complementary literals (`SlotHypotheses.partner_literal`), their ends are distinct
  (`SlotHypotheses.dataLinks_endpoints_nodup`), every literal is linked, and it is solvable, as
  the main clauses and the auxiliary clauses have ground arguments and each clause at a slot
  matches the targets of its slot (`Interaction.solvable_of_groundEnds`).
* **It is connected** (`SlotHypotheses.connected_dataInteraction`): an accepted interaction `Γ`
  with a main clause exists, as the class weights add up to `1` (step (a)), and its links join
  roles whose bases are connected in the interaction of the data
  (`SlotHypotheses.reaches_main_main`), since two data send each leaf to slots of one block when
  the clauses of `u` form a partition (`SlotHypotheses.block_hit_eq`, by step (e)). This is the
  paper's comparison with an accepted interaction, made with `Γ` in place of the case `n = 1`.
* **It has the data, and only them** (`SlotHypotheses.isSlotData_dataInteraction`,
  `IsSlotData.of_iso`, `SlotHypotheses.isSlotData_unique`): so the map from the data to the
  classes is injective, and the class of the data weighs `∏_r u(e_r)`, as the accepted
  interactions with a main clause are trees (step (a), `SlotHypotheses.groupoidWeight_eq`); the
  trees stand for the paper's appeal to free actions.
* **The converse** (`SlotHypotheses.tsum_slotWeight_le_one`) and the identity at the record focus
  (`tsum_slotWeight_countPoint`): `Σ_hit ∏_r W(hit⁻¹(r); e_r) = 1`, given the partition of the
  leaves (step (b)) besides the hypotheses of the classification.

Core declarations used: `Interaction.ofRoles`, `Interaction.roleOcc`,
`Interaction.getElem?_idxOf_of_mem`, `Interaction.ofRoles_getElem?_idxOf`,
`Interaction.exists_role_of_lt`, `Interaction.ofRoles_item`, `Interaction.mem_ofRoles_links`,
`Interaction.linked_roleOcc_of_mem`, `Interaction.ofRoles_endpoints_nodup`,
`Interaction.roleOcc_mem_endpoints_iff`, `Interaction.ofRoles_adjacent` (from
`Interactions.FromRoles`); `Interaction.solvable_of_groundEnds` (from `Interactions.GroundEnds`);
`Interaction.literalPositions`, `Interaction.mem_literalPositions`,
`Interaction.literalPositions_nodup` (from `Execution.Caps`); `Interaction.Reaches.single`,
`Interaction.Reaches.trans`, `Interaction.Reaches.symm`, `Interaction.Reaches.closed` (from
`Interactions.Connectivity`); `Interaction.literals_of_linked`, `Term.subst_of_vars_eq_nil` (from
`Interactions.LinkEnds`); `Interaction.literal_eq_some`, `Interaction.item_eq_some`,
`Interaction.inst_lt_of_literal_eq_some` (from `Interactions.Occurrences`); `Interaction.Iso`
(from `Interactions.Isomorphism`); `Interaction.Linked.symm`, `Occurrence.eq_mk`,
`Occurrence.relabel` (from `Interactions.Interaction`); `Sign.flip_ne` (from
`Interactions.Sign`); `Execution.mk`, `Execution.rep`, `Execution.rep_accepted` (from
`Execution.Execution`); `Execution.mk_eq_mk_iff` (from `Execution.Invariance`);
`Interaction.RoleAssignment` (from `Execution.Roles`); `Interaction.IsTree` (from
`Execution.Trees`). Package declarations used: `Slot`, `Slot.literal`, `Slot.getElem?_literal`,
`Slot.sign_literal`, `Slot.subst_arg`, `PosLeaf`, `slotTarget`, `slotTarget_of_eq`,
`slotTarget_of_hit`, `slotTarget_of_ne`, `SlotClause`, `slotWeight`, `auxClause`,
`out_auxClause`, `pos_eq_zero_of_auxClause`, `mainBlock_literal`,
`IsMarkKind.literalCount_mainBlock_eq_one`, `IsMarkKind.argumentAt_mainBlock`,
`IsMarkKind.pointAndAux_auxClause`, `pointAndAux_apply_of_ne_zero`, `isMarkKind_countKind`,
`SlotHypotheses`, `SlotRole`, `HasRole`, `IsMain`, `IsPoint`, `IsPoint.inst_eq`,
`exists_isMain`, `roleClause`, `IsSlotData`, `IsSlotData.mem_leafSet_of_hit`,
`SlotHypotheses.hit_iff`, `SlotHypotheses.roleAssignment`, `SlotHypotheses.rolePartner_of_linked`,
`SlotHypotheses.getElem?_roleClause`, `SlotHypotheses.exists_isSlotData`,
`SlotHypotheses.u_clause_ne_zero`, `SlotHypotheses.mem_leafSet_clause`,
`SlotHypotheses.matches_of_isSlotData`, `SlotHypotheses.groupoidWeight_eq`, `SlotData`,
`SlotData.weight`, `tsum_slotData_weight`, `one_le_tsum_slotWeight_countPoint` (from `Slots`);
`leafSet_eq_of_mem`, `Slot.block_eq` (from `PartWeights`); `countAt`, `countAt_pos_of_getElem?`,
`exists_getElem?_of_countAt_pos`, `eq_of_countAt_le_one`, `Configuration.head_mem_heads`,
`Configuration.literalCount`, `Configuration.literalCount_eq_countAt_out`,
`Switching.exists_mem_blocks`, `countProgramme_clause` (from `LeafLinks`);
`Switching.nonempty_blocks` (from `UniformChoices`); `Switching.blocks`, `Switching.wellFormed`,
`Formula.DistinctLeaves` (from `Switchings`); `CountIndex`, `countLabel`, `countProgramme` (from
`RecordsCount`); `kindMain`, `kindAux`, `LeafKind` (from `RecordedBlockTests`); `labelCount`,
`labelCount_rep`, `Series.single_apply_self` (from `LabelledClasses`); `Programme.classWeight`,
`Programme.classWeight_mk`, `Series.LiesOn`, `Configuration.out` (from `AtOne.Series`);
`Configuration.leafSet` (from `LeafPartition`); `pointAndAux`, `mainClause`,
`shapeInterpretation`, `recordsCount_blockTests` (from `UniformRecords`); `countKind`,
`countKind_facts`, `points_countKind` (from `NegativeLeaves`); `leafGenerators` (from
`Interpretations`); `markShape` (from `LeafFacts`); `RecAccepts` (from `AtomTests`);
`Formula.points` (from `BlockTests`); `signedOn` (from `InterfacePolars`).
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

namespace AtOne

deriving instance DecidableEq for SlotRole

variable {Sym : Type u} [DecidableEq Sym]

noncomputable instance (s : Sym → Sign) (L : Finset Sym) : Fintype (PosLeaf s L) :=
  Fintype.ofFinite _

/-! ## Positions of literals -/

/-- **The position of the literal at the leaf `a`** in a list, when it has one. -/
noncomputable def posAt (L : Clause Sym) (a : Sym) : ℕ := by
  classical
  exact if h : ∃ (q : ℕ) (x : Literal Sym), L[q]? = some (Item.literal x) ∧ x.symbol = a then
    h.choose else 0

omit [DecidableEq Sym] in
theorem posAt_spec {L : Clause Sym} {a : Sym}
    (h : ∃ (q : ℕ) (x : Literal Sym), L[q]? = some (Item.literal x) ∧ x.symbol = a) :
    ∃ x : Literal Sym, L[posAt L a]? = some (Item.literal x) ∧ x.symbol = a := by
  classical
  have e : posAt L a = h.choose := by
    unfold posAt
    exact dite_eq_left h
  rw [e]
  exact h.choose_spec

/-- A configuration has a literal at each of its leaves. -/
theorem exists_getElem?_of_mem_leafSet {E : Configuration Sym} {a : Sym} (ha : a ∈ E.leafSet) :
    ∃ (q : ℕ) (x : Literal Sym), (Configuration.out E)[q]? = some (Item.literal x) ∧
      x.symbol = a := by
  have h : 0 < E.literalCount a := ha
  rw [Configuration.literalCount_eq_countAt_out] at h
  exact exists_getElem?_of_countAt_pos h

theorem posAt_eq {L : Clause Sym} {a : Sym} (hc : countAt a L ≤ 1) {q : ℕ} {x : Literal Sym}
    (hq : L[q]? = some (Item.literal x)) (hx : x.symbol = a) : q = posAt L a := by
  obtain ⟨y, hy, hya⟩ := posAt_spec ⟨q, x, hq, hx⟩
  exact eq_of_countAt_le_one hc hq hx hy hya

/-- **The base of a role**: an auxiliary role hangs from the clause at its slot; the other roles
are their own base. -/
def SlotRole.base {J R : Type u} : SlotRole J R Sym → SlotRole J R Sym
  | .main b => .main b
  | .point r => .point r
  | .aux r _ => .point r

section Construction

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {mark : Sym → Term Sym} {n : Sym}
  {u : Series Sym} {F : Formula Sym} {w : Switching F} {ρ : Series Sym}
  {τ : w.blocks → Series Sym}

/-- **The block of a leaf of `F`.** -/
noncomputable def blockOf (w : Switching F) {a : Sym} (ha : a ∈ F.leaves) : w.blocks :=
  ⟨(Switching.exists_mem_blocks w ha).choose, (Switching.exists_mem_blocks w ha).choose_spec.1⟩

theorem mem_blockOf (w : Switching F) {a : Sym} (ha : a ∈ F.leaves) : a ∈ (blockOf w ha).1 :=
  (Switching.exists_mem_blocks w ha).choose_spec.2

/-- **A leaf lies in one block.** -/
theorem blockOf_eq (hF : F.DistinctLeaves) {a : Sym} (ha : a ∈ F.leaves) {b : w.blocks}
    (hb : a ∈ b.1) : blockOf w ha = b := by
  by_contra hne
  exact Finset.disjoint_left.1 ((w.wellFormed hF).disjoint _ (blockOf w ha).2 _ b.2
    fun e => hne (Subtype.ext e)) (mem_blockOf w ha) hb

variable (s κ) in
/-- **The other end of the link at the literal of the clause at the slot `r` at the leaf `a`**:
the literal of the slot at its leaf; at a leaf `a` with the sign `+`, the literal of the main
clause at `a` when the data send `a` to `r`, and the auxiliary clause at `a` otherwise. -/
noncomputable def partner (hit : PosLeaf s F.leaves → Slot s κ w.blocks) (r : Slot s κ w.blocks)
    (a : Sym) : SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ := by
  classical
  exact if a = r.literal.symbol then (.main r.1.1, r.1.2)
    else if h : a ∈ F.leaves ∧ s a = .pos then
      (if hit ⟨a, h⟩ = r then
        (.main (blockOf w h.1),
          posAt (Configuration.out (∏ i ∈ (blockOf w h.1).1, kindMain s κ i)) a)
      else (.aux r a, 0))
    else (.aux r a, 0)

theorem partner_of_eq {hit : PosLeaf s F.leaves → Slot s κ w.blocks} {r : Slot s κ w.blocks}
    {a : Sym} (h : a = r.literal.symbol) : partner s κ hit r a = (.main r.1.1, r.1.2) := by
  unfold partner
  rw [ite_eq_left h]

theorem partner_of_hit {hit : PosLeaf s F.leaves → Slot s κ w.blocks} {r : Slot s κ w.blocks}
    {a : Sym} (h : a ∈ F.leaves ∧ s a = .pos) (hh : hit ⟨a, h⟩ = r) :
    partner s κ hit r a = (.main (blockOf w h.1),
      posAt (Configuration.out (∏ i ∈ (blockOf w h.1).1, kindMain s κ i)) a) := by
  have hne : ¬ a = r.literal.symbol := fun he => by
    have := r.sign_literal
    rw [← he, h.2] at this
    cases this
  unfold partner
  rw [ite_eq_right hne, dite_eq_left h, ite_eq_left hh]

theorem partner_of_ne {hit : PosLeaf s F.leaves → Slot s κ w.blocks} {r : Slot s κ w.blocks}
    {a : Sym} (h : a ∈ F.leaves ∧ s a = .pos) (hh : hit ⟨a, h⟩ ≠ r) :
    partner s κ hit r a = (.aux r a, 0) := by
  have hne : ¬ a = r.literal.symbol := fun he => by
    have := r.sign_literal
    rw [← he, h.2] at this
    cases this
  unfold partner
  rw [ite_eq_right hne, dite_eq_left h, ite_eq_right hh]

variable (s κ) in
/-- **The link at a position of the clause at a slot**, to the other end that `partner` gives. -/
noncomputable def linkAt (hit : PosLeaf s F.leaves → Slot s κ w.blocks)
    (clause : Slot s κ w.blocks → Configuration Sym) (r : Slot s κ w.blocks) (q : ℕ) :
    (SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ) ×
      (SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ) :=
  match (Configuration.out (clause r))[q]? with
  | some (.literal x) => ((.point r, q), partner s κ hit r x.symbol)
  | _ => ((.point r, q), (.point r, q))

theorem linkAt_of_getElem? {hit : PosLeaf s F.leaves → Slot s κ w.blocks}
    {clause : Slot s κ w.blocks → Configuration Sym} {r : Slot s κ w.blocks} {q : ℕ}
    {x : Literal Sym} (hq : (Configuration.out (clause r))[q]? = some (.literal x)) :
    linkAt s κ hit clause r q = ((.point r, q), partner s κ hit r x.symbol) := by
  unfold linkAt
  rw [hq]

variable (s κ) in
/-- **The positions of the literals of the clauses at the slots.** -/
noncomputable def pointPositions (clause : Slot s κ w.blocks → Configuration Sym) :
    List (Slot s κ w.blocks × ℕ) :=
  (Finset.univ : Finset (Slot s κ w.blocks)).toList.flatMap fun r =>
    (Interaction.literalPositions (Configuration.out (clause r))).map fun q => (r, q)

theorem mem_pointPositions {clause : Slot s κ w.blocks → Configuration Sym}
    {p : Slot s κ w.blocks × ℕ} :
    p ∈ pointPositions s κ clause ↔
      ∃ x : Literal Sym, (Configuration.out (clause p.1))[p.2]? = some (.literal x) := by
  unfold pointPositions
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, -, hp⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact Interaction.mem_literalPositions.1 hq
  · intro h
    exact ⟨p.1, Finset.mem_toList.2 (Finset.mem_univ _),
      List.mem_map.2 ⟨p.2, Interaction.mem_literalPositions.2 h, rfl⟩⟩

theorem pointPositions_nodup (clause : Slot s κ w.blocks → Configuration Sym) :
    (pointPositions s κ clause).Nodup := by
  unfold pointPositions
  refine List.nodup_flatMap.2 ⟨fun r _ => List.Nodup.map (fun q q' e => (Prod.mk.inj e).2)
    (Interaction.literalPositions_nodup _), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
  intro r r' _ _ hne p hp hp'
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨q', -, e⟩ := List.mem_map.1 hp'
  exact hne (Prod.mk.inj e).1.symm

variable (s κ) in
/-- **The links of the data**: one at each literal of the clause at each slot. -/
noncomputable def dataLinks (hit : PosLeaf s F.leaves → Slot s κ w.blocks)
    (clause : Slot s κ w.blocks → Configuration Sym) :
    List ((SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ) ×
      (SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ)) :=
  (pointPositions s κ clause).map fun p => linkAt s κ hit clause p.1 p.2

theorem mem_dataLinks {hit : PosLeaf s F.leaves → Slot s κ w.blocks}
    {clause : Slot s κ w.blocks → Configuration Sym}
    {l : (SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ) ×
      (SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ)} :
    l ∈ dataLinks s κ hit clause ↔ ∃ (r : Slot s κ w.blocks) (q : ℕ) (x : Literal Sym),
      (Configuration.out (clause r))[q]? = some (.literal x) ∧
        l = ((.point r, q), partner s κ hit r x.symbol) := by
  unfold dataLinks
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := mem_pointPositions.1 hp
    exact ⟨p.1, p.2, x, hx, linkAt_of_getElem? hx⟩
  · rintro ⟨r, q, x, hx, rfl⟩
    exact ⟨(r, q), mem_pointPositions.2 ⟨x, hx⟩, linkAt_of_getElem? hx⟩

variable (s κ) in
/-- **The roles of the data**: the main clause of each block, the clause at each slot, and the
auxiliary clause at each leaf `a` with the sign `+` of the clause at a slot that the data do not
send `a` to. -/
noncomputable def dataRoles (hit : PosLeaf s F.leaves → Slot s κ w.blocks)
    (clause : Slot s κ w.blocks → Configuration Sym) :
    Finset (SlotRole w.blocks (Slot s κ w.blocks) Sym) := by
  classical
  exact Finset.univ.image SlotRole.main ∪ Finset.univ.image SlotRole.point ∪
    (Finset.univ.filter fun p : Slot s κ w.blocks × PosLeaf s F.leaves =>
      p.2.1 ∈ (clause p.1).leafSet ∧ hit p.2 ≠ p.1).image fun p => SlotRole.aux p.1 p.2.1

variable {hit : PosLeaf s F.leaves → Slot s κ w.blocks}
  {clause : Slot s κ w.blocks → Configuration Sym}

theorem main_mem_dataRoles (b : w.blocks) : SlotRole.main b ∈ dataRoles s κ hit clause := by
  classical
  unfold dataRoles
  simp

theorem point_mem_dataRoles (r : Slot s κ w.blocks) :
    SlotRole.point r ∈ dataRoles s κ hit clause := by
  classical
  unfold dataRoles
  simp

theorem aux_mem_dataRoles_iff {r : Slot s κ w.blocks} {a : Sym} :
    SlotRole.aux r a ∈ dataRoles s κ hit clause ↔
      ∃ h : a ∈ F.leaves ∧ s a = .pos, a ∈ (clause r).leafSet ∧ hit ⟨a, h⟩ ≠ r := by
  classical
  unfold dataRoles
  rw [Finset.mem_union, Finset.mem_union]
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨_, -, e⟩ := Finset.mem_image.1 h
      cases e
    · obtain ⟨_, -, e⟩ := Finset.mem_image.1 h
      cases e
    · obtain ⟨p, hp, e⟩ := Finset.mem_image.1 h
      injection e with e₁ e₂
      subst e₁ e₂
      obtain ⟨hm, hne⟩ := (Finset.mem_filter.1 hp).2
      exact ⟨p.2.2, hm, hne⟩
  · rintro ⟨h, hm, hne⟩
    exact Or.inr (Finset.mem_image.2 ⟨(r, ⟨a, h⟩), Finset.mem_filter.2
      ⟨Finset.mem_univ _, hm, hne⟩, rfl⟩)


theorem partner_fst_ne_point (r r' : Slot s κ w.blocks) (a : Sym) (q : ℕ) :
    partner s κ hit r a ≠ (.point r', q) := by
  unfold partner
  split_ifs <;> simp

/-! ## The clauses at the slots -/

/-- **The literals of the clause at a slot**: each is at a leaf of the clause, of `F`, with the
sign of the leaf; the one at a leaf with the sign `-` is at the leaf of the slot; and each is the
only one at its leaf. -/
theorem SlotHypotheses.point_literal (hS : SlotHypotheses s κ mark n u w ρ τ)
    {r : Slot s κ w.blocks} (hcl : SlotClause u mark n hit r (clause r)) {q : ℕ}
    {x : Literal Sym} (hq : (Configuration.out (clause r))[q]? = some (.literal x)) :
    x.symbol ∈ (clause r).leafSet ∧ x.symbol ∈ F.leaves ∧ x.sign = s x.symbol ∧
      (s x.symbol = .neg → x.symbol = r.literal.symbol) ∧
      q = posAt (Configuration.out (clause r)) x.symbol := by
  have hmem : x.symbol ∈ (clause r).leafSet := by
    show 0 < (clause r).literalCount x.symbol
    rw [Configuration.literalCount_eq_countAt_out]
    exact countAt_pos_of_getElem? hq rfl
  have hl := hS.liesOn _ hcl.1 (Configuration.head_mem_heads (List.mem_of_getElem? hq))
  refine ⟨hmem, Finset.mem_coe.1 hl.1, hl.2, fun hs => ?_, ?_⟩
  · obtain ⟨a, -, -, ha⟩ := hS.negative _ hcl.1 ⟨_, hmem⟩
    rw [ha _ hmem hs, ha _ hcl.2.1 r.sign_literal]
  · refine posAt_eq ?_ hq rfl
    rw [← Configuration.literalCount_eq_countAt_out, hS.one _ hcl.1 _ hmem]

/-- **The literal at the other end of a link at the clause at a slot**: it is at the same leaf,
with the opposite sign, and has a ground argument, to which a substitution that solves the
equations of the slot sends the argument of the first literal; its role is a role of the data. -/
theorem SlotHypotheses.partner_literal (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hcl : ∀ r, SlotClause u mark n hit r (clause r)) {r : Slot s κ w.blocks} {q : ℕ}
    {x : Literal Sym} (hq : (Configuration.out (clause r))[q]? = some (.literal x))
    {σ : ℕ → Term Sym} (hσ : ∀ z : Literal Sym, Item.literal z ∈ Configuration.out (clause r) →
      z.arg.subst σ = slotTarget mark n hit r z.symbol) :
    (partner s κ hit r x.symbol).1 ∈ dataRoles s κ hit clause ∧
      ∃ y : Literal Sym, (Configuration.out (roleClause s κ n clause
        (partner s κ hit r x.symbol).1))[(partner s κ hit r x.symbol).2]? = some (.literal y) ∧
        y.symbol = x.symbol ∧ y.sign = (s x.symbol).flip ∧
        (∀ θ : ℕ → Term Sym, y.arg.subst θ = y.arg) ∧ x.arg.subst σ = y.arg := by
  obtain ⟨hmem, hF, -, hneg, -⟩ := hS.point_literal (hcl r) hq
  have hx := hσ x (List.mem_of_getElem? hq)
  by_cases he : x.symbol = r.literal.symbol
  · rw [partner_of_eq he]
    obtain ⟨-, hsign⟩ := mainBlock_literal r.getElem?_literal
    refine ⟨main_mem_dataRoles _, r.literal, r.getElem?_literal, he.symm, ?_,
      Slot.subst_arg hS.kind hS.ground r, ?_⟩
    · rw [hsign, he]
    · rw [hx, slotTarget_of_eq he]
  · have hpos : s x.symbol = .pos := by
      cases hsx : s x.symbol
      · rfl
      · exact absurd (hneg hsx) he
    have h : x.symbol ∈ F.leaves ∧ s x.symbol = .pos := ⟨hF, hpos⟩
    by_cases hh : hit ⟨x.symbol, h⟩ = r
    · rw [partner_of_hit h hh]
      have hc : 0 < countAt x.symbol
          (Configuration.out (∏ i ∈ (blockOf w h.1).1, kindMain s κ i)) := by
        rw [← Configuration.literalCount_eq_countAt_out,
          hS.kind.literalCount_mainBlock_eq_one (mem_blockOf w h.1) hpos]
        exact Nat.one_pos
      obtain ⟨y, hy, hys⟩ := posAt_spec (exists_getElem?_of_countAt_pos hc)
      obtain ⟨-, hsign⟩ := mainBlock_literal hy
      have harg : y.arg = mark x.symbol :=
        hS.kind.argumentAt_mainBlock _ hpos (hS.ground _) y (List.mem_of_getElem? hy) hys
      refine ⟨main_mem_dataRoles _, y, hy, hys, by rw [hsign, hys], ?_, ?_⟩
      · rw [harg]
        exact hS.ground _
      · rw [hx, slotTarget_of_hit h hh, harg]
    · rw [partner_of_ne h hh]
      refine ⟨aux_mem_dataRoles_iff.2 ⟨h, hmem, hh⟩, ⟨(s x.symbol).flip, x.symbol, .symbol n⟩,
        ?_, rfl, rfl, fun _ => rfl, ?_⟩
      · show (Configuration.out (auxClause s n x.symbol))[0]? = _
        rw [out_auxClause]
        rfl
      · rw [hx, slotTarget_of_ne h hh]

/-- **Different literals of the clauses at the slots have different other ends.** -/
theorem SlotHypotheses.partner_inj (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hcl : ∀ r, SlotClause u mark n hit r (clause r)) {r r' : Slot s κ w.blocks} {q q' : ℕ}
    {x x' : Literal Sym} (hq : (Configuration.out (clause r))[q]? = some (.literal x))
    (hq' : (Configuration.out (clause r'))[q']? = some (.literal x'))
    (h : partner s κ hit r x.symbol = partner s κ hit r' x'.symbol) : r = r' ∧ q = q' := by
  obtain ⟨σ, hσ⟩ := (hcl r).2.2.2
  obtain ⟨σ', hσ'⟩ := (hcl r').2.2.2
  obtain ⟨-, y, hy, hys, -⟩ := hS.partner_literal hcl hq hσ
  obtain ⟨-, y', hy', hys', -⟩ := hS.partner_literal hcl hq' hσ'
  rw [h, hy'] at hy
  obtain rfl : y' = y := by
    rw [Option.some.injEq, Item.literal.injEq] at hy
    exact hy
  have hsym : x'.symbol = x.symbol := hys'.symm.trans hys
  obtain ⟨-, hF, -, hneg, hpq⟩ := hS.point_literal (hcl r) hq
  obtain ⟨-, -, -, hneg', hpq'⟩ := hS.point_literal (hcl r') hq'
  suffices hr : r = r' by
    subst hr
    rw [hpq, hpq', hsym]
    exact ⟨rfl, rfl⟩
  rw [hsym] at h hneg'
  by_cases he : x.symbol = r.literal.symbol
  · have hs : s x.symbol = .neg := he ▸ r.sign_literal
    have he' := hneg' hs
    rw [partner_of_eq he, partner_of_eq he'] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext (SlotRole.main.inj h₁) h₂)
  · have hpos : s x.symbol = .pos := by
      cases hsx : s x.symbol
      · rfl
      · exact absurd (hneg hsx) he
    have hk : x.symbol ∈ F.leaves ∧ s x.symbol = .pos := ⟨hF, hpos⟩
    by_cases hh : hit ⟨x.symbol, hk⟩ = r <;> by_cases hh' : hit ⟨x.symbol, hk⟩ = r'
    · exact hh.symm.trans hh'
    · rw [partner_of_hit hk hh, partner_of_ne hk hh'] at h
      cases (Prod.mk.inj h).1
    · rw [partner_of_ne hk hh, partner_of_hit hk hh'] at h
      cases (Prod.mk.inj h).1
    · rw [partner_of_ne hk hh, partner_of_ne hk hh'] at h
      exact (SlotRole.aux.inj (Prod.mk.inj h).1).1

/-- **The ends of the links of the data are distinct.** -/
theorem SlotHypotheses.dataLinks_endpoints_nodup (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hcl : ∀ r, SlotClause u mark n hit r (clause r)) :
    ((dataLinks s κ hit clause).flatMap fun l => [l.1, l.2]).Nodup := by
  have hperm : ∀ L : List ((SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ) ×
      (SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ)),
      (L.flatMap fun l => [l.1, l.2]).Perm (L.map Prod.fst ++ L.map Prod.snd) := by
    intro L
    induction L with
    | nil => exact List.Perm.refl _
    | cons l L ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append]
      exact List.Perm.cons _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)
  rw [(hperm _).nodup_iff, List.nodup_append]
  have hfst : ∀ p ∈ pointPositions s κ clause,
      (linkAt s κ hit clause p.1 p.2).1 = (.point p.1, p.2) := by
    intro p hp
    obtain ⟨x, hx⟩ := mem_pointPositions.1 hp
    rw [linkAt_of_getElem? hx]
  have hsnd : ∀ p ∈ pointPositions s κ clause, ∃ x : Literal Sym,
      (Configuration.out (clause p.1))[p.2]? = some (.literal x) ∧
        (linkAt s κ hit clause p.1 p.2).2 = partner s κ hit p.1 x.symbol := by
    intro p hp
    obtain ⟨x, hx⟩ := mem_pointPositions.1 hp
    exact ⟨x, hx, by rw [linkAt_of_getElem? hx]⟩
  unfold dataLinks
  rw [List.map_map, List.map_map]
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.map_on (fun p hp p' hp' e => ?_) (pointPositions_nodup clause)
    simp only [Function.comp_apply, hfst p hp, hfst p' hp', Prod.mk.injEq,
      SlotRole.point.injEq] at e
    exact Prod.ext e.1 e.2
  · refine List.Nodup.map_on (fun p hp p' hp' e => ?_) (pointPositions_nodup clause)
    obtain ⟨x, hx, ex⟩ := hsnd p hp
    obtain ⟨x', hx', ex'⟩ := hsnd p' hp'
    simp only [Function.comp_apply, ex, ex'] at e
    obtain ⟨h₁, h₂⟩ := hS.partner_inj hcl hx hx' e
    exact Prod.ext h₁ h₂
  · intro a ha b hb e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hb
    obtain ⟨x', -, ex'⟩ := hsnd p' hp'
    simp only [Function.comp_apply, hfst p hp, ex'] at e
    exact partner_fst_ne_point p'.1 p.1 x'.symbol p.2 e.symm

/-! ## The interaction of the data -/

variable (s κ n) in
open Classical in
/-- **The index of a role**: the main clause of a block, the clause at a slot, and the auxiliary
clause at a leaf. -/
noncomputable def roleLab (hτ : ∀ b : w.blocks, τ b (∏ i ∈ b.1, kindMain s κ i) ≠ 0)
    (hρ : ∀ r, ρ (clause r) ≠ 0) :
    SlotRole w.blocks (Slot s κ w.blocks) Sym → CountIndex ρ τ
  | .main b => Sum.inr ⟨b, ⟨∏ i ∈ b.1, kindMain s κ i, hτ b⟩⟩
  | .point r => Sum.inl ⟨clause r, hρ r⟩
  | .aux r a => if h : ρ (auxClause s n a) ≠ 0 then Sum.inl ⟨auxClause s n a, h⟩
      else Sum.inl ⟨clause r, hρ r⟩

variable (s κ n hit clause) in
/-- **The interaction of the data**: the roles of the data as instances, and the links of the
data. -/
noncomputable def dataInteraction (hτ : ∀ b : w.blocks, τ b (∏ i ∈ b.1, kindMain s κ i) ≠ 0)
    (hρ : ∀ r, ρ (clause r) ≠ 0) : TranscendentalSyntax.Interaction (CountIndex ρ τ) :=
  Interaction.ofRoles (dataRoles s κ hit clause).toList (roleLab s κ n hτ hρ)
    (dataLinks s κ hit clause)

variable {hτ : ∀ b : w.blocks, τ b (∏ i ∈ b.1, kindMain s κ i) ≠ 0}
  {hρ : ∀ r, ρ (clause r) ≠ 0}

theorem SlotHypotheses.clause_roleLab (hS : SlotHypotheses s κ mark n u w ρ τ)
    {x : SlotRole w.blocks (Slot s κ w.blocks) Sym} (hx : x ∈ dataRoles s κ hit clause) :
    (countProgramme ρ τ).clause (roleLab s κ n hτ hρ x) =
      Configuration.out (roleClause s κ n clause x) := by
  cases x with
  | main b => rw [countProgramme_clause]; rfl
  | point r => rw [countProgramme_clause]; rfl
  | aux r a =>
    obtain ⟨h, -, -⟩ := aux_mem_dataRoles_iff.1 hx
    have hne : ρ (auxClause s n a) ≠ 0 := by
      rw [hS.series, hS.kind.pointAndAux_auxClause hS.distinct w hS.liesOn h.1 h.2]
      exact one_ne_zero
    show (countProgramme ρ τ).clause (dite _ _ _) = _
    rw [dite_eq_left hne, countProgramme_clause]
    rfl

theorem countLabel_roleLab {x : SlotRole w.blocks (Slot s κ w.blocks) Sym} {b : w.blocks} :
    countLabel ρ τ (roleLab s κ n hτ hρ x) = some b ↔ x = .main b := by
  cases x with
  | main b' =>
    show some b' = some b ↔ _
    rw [Option.some.injEq, SlotRole.main.injEq]
  | point r =>
    show (none : Option w.blocks) = some b ↔ _
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | aux r a =>
    show countLabel ρ τ (dite _ _ _) = some b ↔ _
    split_ifs
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem SlotHypotheses.literal_dataInteraction (hS : SlotHypotheses s κ mark n u w ρ τ)
    {x : SlotRole w.blocks (Slot s κ w.blocks) Sym} (hx : x ∈ dataRoles s κ hit clause) (p : ℕ)
    {y : Literal Sym} :
    (dataInteraction s κ n hit clause hτ hρ).literal (countProgramme ρ τ).clause
        (Interaction.roleOcc (dataRoles s κ hit clause).toList (x, p)) = some y ↔
      (Configuration.out (roleClause s κ n clause x))[p]? = some (.literal y) := by
  rw [Interaction.literal_eq_some, dataInteraction,
    Interaction.ofRoles_item (Finset.mem_toList.2 hx), hS.clause_roleLab hx]

theorem SlotHypotheses.mem_roles_of_mem_dataLinks (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hcl : ∀ r, SlotClause u mark n hit r (clause r)) :
    ∀ l ∈ dataLinks s κ hit clause, l.1.1 ∈ (dataRoles s κ hit clause).toList ∧
      l.2.1 ∈ (dataRoles s κ hit clause).toList := by
  intro l hl
  obtain ⟨r, q, x, hq, rfl⟩ := mem_dataLinks.1 hl
  obtain ⟨σ, hσ⟩ := (hcl r).2.2.2
  exact ⟨Finset.mem_toList.2 (point_mem_dataRoles r),
    Finset.mem_toList.2 (hS.partner_literal hcl hq hσ).1⟩

/-- **The interaction of the data has one instance of each main clause.** -/
theorem labelCount_dataInteraction (b : w.blocks) :
    labelCount (countLabel ρ τ) b (dataInteraction s κ n hit clause hτ hρ) = 1 := by
  unfold labelCount dataInteraction Interaction.ofRoles
  rw [List.countP_map]
  have e : ((dataRoles s κ hit clause).toList.countP
      ((fun i => decide (countLabel ρ τ i = some b)) ∘ roleLab s κ n hτ hρ)) =
      (dataRoles s κ hit clause).toList.count (.main b) := by
    rw [List.count]
    refine List.countP_congr fun x _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq, beq_iff_eq, countLabel_roleLab]
  rw [e]
  exact List.count_eq_one_of_mem (Finset.nodup_toList _)
    (Finset.mem_toList.2 (main_mem_dataRoles b))

/-- **The interaction of the data is accepted** once it is connected: its links join
complementary literals, each literal is linked once, and the clauses at the slots solve their
equations. -/
theorem SlotHypotheses.accepted_dataInteraction (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hcl : ∀ r, SlotClause u mark n hit r (clause r))
    (hconn : ∀ m < (dataInteraction s κ n hit clause hτ hρ).instances.length,
      (dataInteraction s κ n hit clause hτ hρ).Reaches 0 m) :
    (dataInteraction s κ n hit clause hτ hρ).Accepted (countProgramme ρ τ).clause
      (· ∈ (↑F.leaves : Set Sym)) .closed := by
  have hrl := hS.mem_roles_of_mem_dataLinks hcl
  -- each link joins a literal of the clause at a slot to its other end
  have hlink : ∀ l ∈ (dataInteraction s κ n hit clause hτ hρ).links,
      ∃ (r : Slot s κ w.blocks) (q : ℕ) (x : Literal Sym),
        (Configuration.out (clause r))[q]? = some (.literal x) ∧
        l.1 = Interaction.roleOcc (dataRoles s κ hit clause).toList (.point r, q) ∧
        l.2 = Interaction.roleOcc (dataRoles s κ hit clause).toList
          (partner s κ hit r x.symbol) := by
    rintro ⟨o, o'⟩ hl
    obtain ⟨l', hl', e₁, e₂⟩ := Interaction.mem_ofRoles_links.1 hl
    obtain ⟨r, q, x, hq, rfl⟩ := mem_dataLinks.1 hl'
    exact ⟨r, q, x, hq, e₁.symm, e₂.symm⟩
  have hends : ∀ l ∈ (dataInteraction s κ n hit clause hτ hρ).links, ∃ (r : Slot s κ w.blocks)
      (x y : Literal Sym), (dataInteraction s κ n hit clause hτ hρ).literal
        (countProgramme ρ τ).clause l.1 = some x ∧
      (dataInteraction s κ n hit clause hτ hρ).literal (countProgramme ρ τ).clause l.2 = some y ∧
      l.1.inst = (dataRoles s κ hit clause).toList.idxOf (.point r) ∧
      x.symbol ∈ F.leaves ∧ x.sign = s x.symbol ∧ y.symbol = x.symbol ∧
      y.sign = (s x.symbol).flip ∧ (∀ θ : ℕ → Term Sym, y.arg.subst θ = y.arg) ∧
      x.arg.subst (hcl r).2.2.2.choose = y.arg := by
    intro l hl
    obtain ⟨r, q, x, hq, e₁, e₂⟩ := hlink l hl
    obtain ⟨hrole, y, hy, hys, hysign, hyg, hxy⟩ :=
      hS.partner_literal hcl hq (hcl r).2.2.2.choose_spec
    obtain ⟨-, hF, hxs, -, -⟩ := hS.point_literal (hcl r) hq
    refine ⟨r, x, y, ?_, ?_, by rw [e₁]; rfl, hF, hxs, hys, hysign, hyg, hxy⟩
    · rw [e₁, hS.literal_dataInteraction (point_mem_dataRoles r)]
      exact hq
    · rw [e₂, ← Prod.mk.eta (p := partner s κ hit r x.symbol),
        hS.literal_dataInteraction hrole]
      exact hy
  refine ⟨⟨?_, ?_, Interaction.ofRoles_endpoints_nodup hrl (hS.dataLinks_endpoints_nodup hcl),
    hconn⟩, ?_, ?_⟩
  · -- nonempty
    obtain ⟨b⟩ := Switching.nonempty_blocks w
    show (dataRoles s κ hit clause).toList.map _ ≠ []
    exact List.ne_nil_of_mem (List.mem_map_of_mem (Finset.mem_toList.2 (main_mem_dataRoles b)))
  · -- complementary
    intro l hl
    obtain ⟨r, x, y, hx, hy, -, hF, hxs, hys, hysign, hyg, hxy⟩ := hends l hl
    refine ⟨x, y, hx, hy, Finset.mem_coe.2 hF, ?_, hys.symm, (hcl r).2.2.2.choose,
      (hcl r).2.2.2.choose, ?_⟩
    · rw [hxs, hysign]
      exact (Sign.flip_ne _).symm
    · rw [hxy, hyg]
  · -- solvable
    let σ : ℕ → ℕ → Term Sym := fun m => match (dataRoles s κ hit clause).toList[m]? with
      | some (.point r) => (hcl r).2.2.2.choose
      | _ => fun v => .var v
    refine Interaction.solvable_of_groundEnds σ fun l hl => ?_
    obtain ⟨r, x, y, hx, hy, hinst, -, -, -, -, hyg, hxy⟩ := hends l hl
    refine ⟨x, y, hx, hy, Or.inl ⟨hyg, ?_⟩⟩
    have hσ : σ l.1.inst = (hcl r).2.2.2.choose := by
      simp only [σ, hinst,
        Interaction.getElem?_idxOf_of_mem (Finset.mem_toList.2 (point_mem_dataRoles r))]
    rw [hσ, hxy]
  · -- complete
    intro o y hy hA
    obtain ⟨x, hx, hm⟩ := Interaction.exists_role_of_lt (Finset.nodup_toList _)
      (Interaction.inst_lt_of_literal_eq_some hy)
    have ho : o = Interaction.roleOcc (dataRoles s κ hit clause).toList (x, o.pos) :=
      Occurrence.eq_mk hm rfl
    rw [ho] at hy ⊢
    rw [hS.literal_dataInteraction (Finset.mem_toList.1 hx)] at hy
    rw [dataInteraction, Interaction.roleOcc_mem_endpoints_iff hrl hx]
    cases x with
    | point r =>
      exact ⟨_, mem_dataLinks.2 ⟨r, o.pos, y, hy, rfl⟩, Or.inl rfl⟩
    | main b =>
      obtain ⟨hmem, -⟩ := mainBlock_literal hy
      cases hsy : s y.symbol with
      | neg =>
        let r₀ : Slot s κ w.blocks := ⟨(b, o.pos), y, hy, hsy⟩
        obtain ⟨q₀, x₀, hq₀, hx₀⟩ := exists_getElem?_of_mem_leafSet (hcl r₀).2.1
        exact ⟨_, mem_dataLinks.2 ⟨r₀, q₀, x₀, hq₀, rfl⟩, Or.inr (partner_of_eq hx₀)⟩
      | pos =>
        have hF : y.symbol ∈ F.leaves :=
          Finset.mem_coe.1 ((w.wellFormed hS.distinct).subset _ b.2 hmem)
        have h : y.symbol ∈ F.leaves ∧ s y.symbol = .pos := ⟨hF, hsy⟩
        obtain ⟨q₀, x₀, hq₀, hx₀⟩ :=
          exists_getElem?_of_mem_leafSet ((hcl (hit ⟨y.symbol, h⟩)).2.2.1 ⟨y.symbol, h⟩ rfl)
        refine ⟨_, mem_dataLinks.2 ⟨hit ⟨y.symbol, h⟩, q₀, x₀, hq₀, rfl⟩, Or.inr ?_⟩
        have hx₀' : x₀.symbol = y.symbol := hx₀
        have h' : x₀.symbol ∈ F.leaves ∧ s x₀.symbol = .pos := hx₀' ▸ h
        have hb : x₀.symbol ∈ b.1 := hx₀' ▸ hmem
        rw [partner_of_hit h' (by simp only [hx₀']), blockOf_eq hS.distinct h'.1 hb]
        refine Prod.ext rfl (posAt_eq ?_ hy hx₀'.symm).symm
        rw [← Configuration.literalCount_eq_countAt_out, hx₀']
        show Configuration.literalCount y.symbol (∏ i ∈ b.1, kindMain s κ i) ≤ 1
        rw [hS.kind.literalCount_mainBlock_eq_one hmem hsy]
    | aux r a =>
      obtain ⟨h, hmem, hne⟩ := aux_mem_dataRoles_iff.1 (Finset.mem_toList.1 hx)
      have hp := pos_eq_zero_of_auxClause hy
      obtain ⟨q₀, x₀, hq₀, hx₀⟩ := exists_getElem?_of_mem_leafSet hmem
      refine ⟨_, mem_dataLinks.2 ⟨r, q₀, x₀, hq₀, rfl⟩, Or.inr ?_⟩
      have h' : x₀.symbol ∈ F.leaves ∧ s x₀.symbol = .pos := hx₀ ▸ h
      rw [partner_of_ne h' (by simp only [hx₀]; exact hne), hx₀, hp]

/-! ## Connectedness -/

variable (s κ hit clause) in
/-- **The instance of a role** in the interaction of the data. -/
noncomputable abbrev roleInst (x : SlotRole w.blocks (Slot s κ w.blocks) Sym) : ℕ :=
  (dataRoles s κ hit clause).toList.idxOf x

theorem reaches_of_mem_dataLinks {l : (SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ) ×
      (SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ)} (hl : l ∈ dataLinks s κ hit clause) :
    (dataInteraction s κ n hit clause hτ hρ).Reaches (roleInst s κ hit clause l.1.1)
      (roleInst s κ hit clause l.2.1) :=
  Interaction.Reaches.single (Interaction.ofRoles_adjacent hl)

/-- **The clause at a slot is linked to the main clause of its block.** -/
theorem reaches_main_point (hcl : ∀ r, SlotClause u mark n hit r (clause r))
    (r : Slot s κ w.blocks) :
    (dataInteraction s κ n hit clause hτ hρ).Reaches (roleInst s κ hit clause (.main r.1.1))
      (roleInst s κ hit clause (.point r)) := by
  obtain ⟨q, x, hq, hx⟩ := exists_getElem?_of_mem_leafSet (hcl r).2.1
  have hl : ((.point r, q), partner s κ hit r x.symbol) ∈ dataLinks s κ hit clause :=
    mem_dataLinks.2 ⟨r, q, x, hq, rfl⟩
  rw [partner_of_eq hx] at hl
  exact (reaches_of_mem_dataLinks hl).symm

/-- **The clause at the slot `hit a` is linked to the main clause of the block of `a`.** -/
theorem reaches_point_main (hF : F.DistinctLeaves) (hcl : ∀ r, SlotClause u mark n hit r (clause r))
    (a : PosLeaf s F.leaves) {b : w.blocks} (hb : a.1 ∈ b.1) :
    (dataInteraction s κ n hit clause hτ hρ).Reaches (roleInst s κ hit clause (.point (hit a)))
      (roleInst s κ hit clause (.main b)) := by
  obtain ⟨q, x, hq, hx⟩ := exists_getElem?_of_mem_leafSet ((hcl (hit a)).2.2.1 a rfl)
  have ha : x.symbol ∈ F.leaves ∧ s x.symbol = .pos := by rw [hx]; exact a.2
  have hxa : (⟨x.symbol, ha⟩ : PosLeaf s F.leaves) = a := Subtype.ext hx
  have hl : ((.point (hit a), q), partner s κ hit (hit a) x.symbol) ∈ dataLinks s κ hit clause :=
    mem_dataLinks.2 ⟨hit a, q, x, hq, rfl⟩
  have hxb : x.symbol ∈ b.1 := by rw [hx]; exact hb
  rw [partner_of_hit ha (by rw [hxa]), blockOf_eq hF ha.1 hxb] at hl
  exact reaches_of_mem_dataLinks hl

/-- **An auxiliary clause is linked to the clause at its slot.** -/
theorem reaches_point_aux {r : Slot s κ w.blocks} {a : Sym}
    (h : SlotRole.aux r a ∈ dataRoles s κ hit clause) :
    (dataInteraction s κ n hit clause hτ hρ).Reaches (roleInst s κ hit clause (.point r))
      (roleInst s κ hit clause (.aux r a)) := by
  obtain ⟨ha, hm, hne⟩ := aux_mem_dataRoles_iff.1 h
  obtain ⟨q, x, hq, hx⟩ := exists_getElem?_of_mem_leafSet hm
  have ha' : x.symbol ∈ F.leaves ∧ s x.symbol = .pos := by rw [hx]; exact ha
  have hl : ((.point r, q), partner s κ hit r x.symbol) ∈ dataLinks s κ hit clause :=
    mem_dataLinks.2 ⟨r, q, x, hq, rfl⟩
  rw [partner_of_ne ha' (by simp only [hx]; exact hne), hx] at hl
  exact reaches_of_mem_dataLinks hl

/-- **Two data send a leaf to slots of one block**, when the clauses of `u` form a partition:
the clauses at the two slots share the leaf, so they have the same leaves and the same leaf with
the sign `-` (step (e)), which is the leaf of both slots. -/
theorem SlotHypotheses.block_hit_eq (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    {hit' : PosLeaf s F.leaves → Slot s κ w.blocks}
    {clause' : Slot s κ w.blocks → Configuration Sym}
    (hcl : ∀ r, SlotClause u mark n hit r (clause r))
    (hcl' : ∀ r, SlotClause u mark n hit' r (clause' r)) (a : PosLeaf s F.leaves) :
    (hit a).1.1 = (hit' a).1.1 := by
  have he := leafSet_eq_of_mem hpart (hcl (hit a)).1 (hcl' (hit' a)).1
    ((hcl (hit a)).2.2.1 a rfl) ((hcl' (hit' a)).2.2.1 a rfl)
  obtain ⟨c, -, -, hc⟩ := hS.negative _ (hcl (hit a)).1 ⟨_, (hcl (hit a)).2.1⟩
  have h' : (hit' a).literal.symbol ∈ (clause (hit a)).leafSet := by
    rw [he]
    exact (hcl' (hit' a)).2.1
  exact Slot.block_eq hS.distinct ((hc _ (hcl (hit a)).2.1 (hit a).sign_literal).trans
    (hc _ h' (hit' a).sign_literal).symm)

/-- **The main clauses are connected in the interaction of the data**: an accepted interaction
`Γ` with one instance of each main clause is connected, and its links join roles whose bases
are connected in the interaction of the data. -/
theorem SlotHypotheses.reaches_main_main (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hcl : ∀ r, SlotClause u mark n hit r (clause r))
    {Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b Γ = 1) (b b' : w.blocks) :
    (dataInteraction s κ n hit clause hτ hρ).Reaches (roleInst s κ hit clause (.main b))
      (roleInst s κ hit clause (.main b')) := by
  obtain ⟨hit₀, clause₀, hD₀⟩ := hS.exists_isSlotData hΓ h1
  have hcl₀ : ∀ r, SlotClause u mark n hit₀ r (clause₀ r) := fun r =>
    ⟨hS.u_clause_ne_zero hΓ hD₀ r, hS.mem_leafSet_clause hΓ hD₀ r,
      fun _ ha => hD₀.mem_leafSet_of_hit hΓ h1 ha, hS.matches_of_isSlotData hΓ h1 hD₀ r⟩
  have hblock := hS.block_hit_eq hpart hcl hcl₀
  have hr := hS.roleAssignment hΓ h1
  -- from the slot of `hit₀ a` to the slot of `hit a`
  have hhit : ∀ a : PosLeaf s F.leaves,
      (dataInteraction s κ n hit clause hτ hρ).Reaches (roleInst s κ hit clause (.point (hit₀ a)))
        (roleInst s κ hit clause (.point (hit a))) := fun a => by
    have h₂ := reaches_main_point (hτ := hτ) (hρ := hρ) hcl (hit a)
    rw [hblock a] at h₂
    exact (reaches_main_point hcl (hit₀ a)).symm.trans h₂
  have key : ∀ {o o' : Occurrence}, Γ.Linked o o' →
      ∀ {x x' : SlotRole w.blocks (Slot s κ w.blocks) Sym},
      HasRole s κ n Γ o.inst x → HasRole s κ n Γ o'.inst x' →
      (dataInteraction s κ n hit clause hτ hρ).Reaches (roleInst s κ hit clause x.base)
        (roleInst s κ hit clause x'.base) := by
    intro o o' hlk x x' hx hx'
    obtain ⟨z, -, hz, -, -, -, -⟩ := Interaction.literals_of_linked hΓ.admissible hlk
    have hp := hS.rolePartner_of_linked hΓ h1 hD₀ hlk hx hx' hz
    cases x with
    | main b₁ =>
      rcases hp with ⟨-, h, rfl⟩ | ⟨h, rfl⟩
      · exact reaches_main_point (hτ := hτ) (hρ := hρ) hcl (⟨(b₁, o.pos), h⟩ : Slot s κ w.blocks)
      · have hmem : z.symbol ∈ b₁.1 :=
          (mainBlock_literal (hS.getElem?_roleClause hΓ h1 hD₀ hx hz)).1
        exact (reaches_point_main hS.distinct hcl ⟨z.symbol, h⟩ hmem).symm.trans
          (hhit ⟨z.symbol, h⟩).symm
    | point r =>
      rcases hp with ⟨-, rfl, -⟩ | ⟨h, rfl, b₂, rfl, hmem⟩ | ⟨-, -, rfl⟩
      · exact (reaches_main_point hcl r).symm
      · exact (hhit ⟨z.symbol, h⟩).trans (reaches_point_main hS.distinct hcl ⟨z.symbol, h⟩ hmem)
      · exact .refl _
    | aux r a =>
      obtain rfl := hp
      exact .refl _
  have hlt : ∀ l ∈ Γ.links, l.1.inst < Γ.instances.length ∧ l.2.inst < Γ.instances.length :=
    fun l hl => by
      obtain ⟨z, z', hz, hz', -⟩ := Interaction.literals_of_linked hΓ.admissible
        (Or.inl hl : Γ.Linked l.1 l.2)
      exact ⟨Interaction.inst_lt_of_literal_eq_some hz, Interaction.inst_lt_of_literal_eq_some hz'⟩
  have hclosed : ∀ l ∈ Γ.links,
      (∃ x, HasRole s κ n Γ l.1.inst x ∧ (dataInteraction s κ n hit clause hτ hρ).Reaches
        (roleInst s κ hit clause (.main b)) (roleInst s κ hit clause x.base)) ↔
      (∃ x, HasRole s κ n Γ l.2.inst x ∧ (dataInteraction s κ n hit clause hτ hρ).Reaches
        (roleInst s κ hit clause (.main b)) (roleInst s κ hit clause x.base)) := by
    intro l hl
    have hlk : Γ.Linked l.1 l.2 := Or.inl hl
    constructor
    · rintro ⟨x, hx, hreach⟩
      obtain ⟨x', hx'⟩ := hr.exists_role _ (hlt l hl).2
      exact ⟨x', hx', hreach.trans (key hlk hx hx')⟩
    · rintro ⟨x', hx', hreach⟩
      obtain ⟨x, hx⟩ := hr.exists_role _ (hlt l hl).1
      exact ⟨x, hx, hreach.trans (key hlk.symm hx' hx)⟩
  obtain ⟨m, hm⟩ := exists_isMain h1 b
  obtain ⟨m', hm'⟩ := exists_isMain h1 b'
  have hreach : Γ.Reaches m m' :=
    (hΓ.admissible.connected m (hr.lt m (.main b) hm)).symm.trans
      (hΓ.admissible.connected m' (hr.lt m' (.main b') hm'))
  obtain ⟨x, hx, hxr⟩ := Interaction.Reaches.closed (S := fun k => ∃ x, HasRole s κ n Γ k x ∧
    (dataInteraction s κ n hit clause hτ hρ).Reaches (roleInst s κ hit clause (.main b))
      (roleInst s κ hit clause x.base)) hclosed hreach ⟨.main b, hm, .refl _⟩
  obtain rfl := hr.unique m' x (.main b') hx hm'
  exact hxr

/-- **The interaction of the data is connected.** -/
theorem SlotHypotheses.connected_dataInteraction (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hcl : ∀ r, SlotClause u mark n hit r (clause r))
    {Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b Γ = 1) :
    ∀ m < (dataInteraction s κ n hit clause hτ hρ).instances.length,
      (dataInteraction s κ n hit clause hτ hρ).Reaches 0 m := by
  have hbase : ∀ x ∈ (dataRoles s κ hit clause).toList, ∃ b,
      (dataInteraction s κ n hit clause hτ hρ).Reaches (roleInst s κ hit clause (.main b))
        (roleInst s κ hit clause x) := by
    intro x hx
    cases x with
    | main b => exact ⟨b, .refl _⟩
    | point r => exact ⟨r.1.1, reaches_main_point hcl r⟩
    | aux r a =>
      exact ⟨r.1.1, (reaches_main_point hcl r).trans
        (reaches_point_aux (Finset.mem_toList.1 hx))⟩
  intro m hm
  obtain ⟨x₀, hx₀, e₀⟩ := Interaction.exists_role_of_lt (Finset.nodup_toList _)
    (lt_of_le_of_lt (Nat.zero_le m) hm)
  obtain ⟨x, hx, e⟩ := Interaction.exists_role_of_lt (Finset.nodup_toList _) hm
  obtain ⟨b₀, h₀⟩ := hbase x₀ hx₀
  obtain ⟨b, hb⟩ := hbase x hx
  have h := h₀.symm.trans ((hS.reaches_main_main hpart hcl hΓ h1 b₀ b).trans hb)
  unfold roleInst at h
  rwa [← e₀, ← e] at h

/-! ## The data of the interaction -/

theorem isMain_dataInteraction (b : w.blocks) :
    IsMain (dataInteraction s κ n hit clause hτ hρ) (roleInst s κ hit clause (.main b)) b :=
  ⟨_, Interaction.ofRoles_getElem?_idxOf (Finset.mem_toList.2 (main_mem_dataRoles b)), rfl⟩

theorem isPoint_dataInteraction (hcl : ∀ r, SlotClause u mark n hit r (clause r))
    (r : Slot s κ w.blocks) :
    IsPoint (dataInteraction s κ n hit clause hτ hρ) (roleInst s κ hit clause (.point r))
      r.1.1 r.1.2 := by
  obtain ⟨q, x, hq, hx⟩ := exists_getElem?_of_mem_leafSet (hcl r).2.1
  have hl : ((.point r, q), partner s κ hit r x.symbol) ∈ dataLinks s κ hit clause :=
    mem_dataLinks.2 ⟨r, q, x, hq, rfl⟩
  rw [partner_of_eq hx] at hl
  exact ⟨_, q, isMain_dataInteraction _, (Interaction.linked_roleOcc_of_mem hl).symm⟩

/-- **The interaction of the data has the data.** -/
theorem SlotHypotheses.isSlotData_dataInteraction (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hcl : ∀ r, SlotClause u mark n hit r (clause r)) :
    IsSlotData (dataInteraction s κ n hit clause hτ hρ) hit clause := by
  refine ⟨fun r => ⟨_, hρ r, isPoint_dataInteraction hcl r,
    Interaction.ofRoles_getElem?_idxOf (Finset.mem_toList.2 (point_mem_dataRoles r))⟩,
    fun a => ?_⟩
  obtain ⟨q, x, hq, hx⟩ := exists_getElem?_of_mem_leafSet ((hcl (hit a)).2.2.1 a rfl)
  have ha : x.symbol ∈ F.leaves ∧ s x.symbol = .pos := by rw [hx]; exact a.2
  have hxa : (⟨x.symbol, ha⟩ : PosLeaf s F.leaves) = a := Subtype.ext hx
  have hl : ((.point (hit a), q), partner s κ hit (hit a) x.symbol) ∈ dataLinks s κ hit clause :=
    mem_dataLinks.2 ⟨hit a, q, x, hq, rfl⟩
  rw [partner_of_hit ha (by rw [hxa])] at hl
  refine ⟨_, q, _, _, x, blockOf w ha.1, isPoint_dataInteraction hcl _,
    isMain_dataInteraction _, ?_, hx, Interaction.linked_roleOcc_of_mem hl⟩
  exact (hS.literal_dataInteraction (point_mem_dataRoles _) q).2 hq

end Construction

/-! ## The converse -/

section Converse

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {mark : Sym → Term Sym} {n : Sym}
  {u : Series Sym} {F : Formula Sym} {w : Switching F} {ρ : Series Sym}
  {τ : w.blocks → Series Sym} {δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
  {hit : PosLeaf s F.leaves → Slot s κ w.blocks} {clause : Slot s κ w.blocks → Configuration Sym}

/-- **Isomorphic interactions have the same data.** -/
theorem IsSlotData.of_iso {δ' : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
    (e : Interaction.Iso δ δ') (hD : IsSlotData δ hit clause) : IsSlotData δ' hit clause := by
  have hlk : ∀ {o o' : Occurrence}, δ.Linked o o' →
      δ'.Linked (o.relabel e.toFun) (o'.relabel e.toFun) := by
    intro o o' h
    rcases h with h | h
    · exact e.links_fwd _ h
    · exact (e.links_fwd _ h).symm
  have hmain : ∀ {m : ℕ} {b : w.blocks}, IsMain δ m b → IsMain δ' (e.toFun m) b := by
    rintro m b ⟨i, hi, hl⟩
    exact ⟨i, (e.label m (List.getElem?_eq_some_iff.1 hi).1).trans hi, hl⟩
  have hpoint : ∀ {m : ℕ} {b : w.blocks} {q : ℕ}, IsPoint δ m b q →
      IsPoint δ' (e.toFun m) b q := by
    rintro m b q ⟨m', q', hm', h⟩
    exact ⟨e.toFun m', q', hmain hm', hlk h⟩
  refine ⟨fun r => ?_, fun a => ?_⟩
  · obtain ⟨m, hE, hm, hi⟩ := hD.clause_spec r
    exact ⟨e.toFun m, hE, hpoint hm, (e.label m (List.getElem?_eq_some_iff.1 hi).1).trans hi⟩
  · obtain ⟨m, q, m', q', x, b, hm, hm', hx, hxa, h⟩ := hD.hit_spec a
    refine ⟨e.toFun m, q, e.toFun m', q', x, b, hpoint hm, hmain hm', ?_, hxa, hlk h⟩
    rw [Interaction.literal_eq_some, Interaction.item_eq_some] at hx ⊢
    obtain ⟨i, hi, hq⟩ := hx
    exact ⟨i, (e.label m (List.getElem?_eq_some_iff.1 hi).1).trans hi, hq⟩

/-- **An accepted interaction with one instance of each main clause has one data.** -/
theorem SlotHypotheses.isSlotData_unique (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1)
    {hit' : PosLeaf s F.leaves → Slot s κ w.blocks}
    {clause' : Slot s κ w.blocks → Configuration Sym} (hD : IsSlotData δ hit clause)
    (hD' : IsSlotData δ hit' clause') : hit = hit' ∧ clause = clause' := by
  refine ⟨funext fun a => ?_, funext fun r => ?_⟩
  · obtain ⟨m, q, -, -, x, -, hm, -, hx, hxa, -⟩ := hD.hit_spec a
    have ha : x.symbol ∈ F.leaves ∧ s x.symbol = .pos := by rw [hxa]; exact a.2
    have hxa' : (⟨x.symbol, ha⟩ : PosLeaf s F.leaves) = a := Subtype.ext hxa
    have h := (hS.hit_iff hδ h1 hD (r := hit a) hm hx ha).1 (by rw [hxa'])
    have h' := (hS.hit_iff hδ h1 hD' (r := hit a) hm hx ha).2 h
    rw [hxa'] at h'
    exact h'.symm
  · obtain ⟨m, hE, hm, hi⟩ := hD.clause_spec r
    obtain ⟨m', hE', hm', hi'⟩ := hD'.clause_spec r
    obtain rfl := IsPoint.inst_eq hδ h1 hm hm'
    rw [hi, Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hi'
    exact hi'

variable (hτ : ∀ b : w.blocks, τ b (∏ i ∈ b.1, kindMain s κ i) ≠ 0)
  (hρ : ∀ E, u E ≠ 0 → ρ E ≠ 0)

/-- **The interaction of valid data.** -/
noncomputable def SlotData.interaction (x : SlotData s κ mark n u w) :
    TranscendentalSyntax.Interaction (CountIndex ρ τ) :=
  dataInteraction s κ n x.1 (fun r => (x.2 r).1) hτ fun r => hρ _ (x.2 r).2.1

/-- **Step (f) of the proof of the theorem "Tight types at F_rec"** (LOG-154), the converse:
when the clauses of `u` form a partition and the accepted interactions with a main clause have
one instance of each main clause and are trees, with class weights adding up to `1` (step (a)),
then `Σ_hit ∏_r W(hit⁻¹(r); e_r) ≤ 1`. Valid data give an interaction with one instance of each
main clause, of the clause at each slot, and of the auxiliary clause at each leaf with the sign
`+` of the clause at a slot that the data do not send there; it is accepted, it is connected as
an accepted interaction with a main clause is, and isomorphic interactions have the same data. -/
theorem SlotHypotheses.tsum_slotWeight_le_one (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hmain : ∀ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
      δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed →
      (∃ j, labelCount (countLabel ρ τ) j δ ≠ 0) →
      (∀ j, labelCount (countLabel ρ τ) j δ = 1) ∧ δ.IsTree)
    (hsum : ∑' c : {c : Execution (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed //
        ∃ j, labelCount (countLabel ρ τ) j
          (Execution.rep (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed c) ≠ 0},
        (countProgramme ρ τ).classWeight ↑F.leaves c = 1) :
    ∑' hit : PosLeaf s F.leaves → Slot s κ w.blocks, ∏ r, slotWeight u mark n hit r ≤ 1 := by
  obtain ⟨c₀⟩ : Nonempty {c : Execution (countProgramme ρ τ).clause
      (· ∈ (↑F.leaves : Set Sym)) .closed // ∃ j, labelCount (countLabel ρ τ) j
        (Execution.rep (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed c) ≠ 0} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [tsum_empty] at hsum
    exact zero_ne_one hsum
  have hΓ := Execution.rep_accepted _ _ _ c₀.1
  have h1Γ := (hmain _ hΓ c₀.2).1
  have hτ : ∀ b : w.blocks, τ b (∏ i ∈ b.1, kindMain s κ i) ≠ 0 := fun b => by
    rw [hS.tests b, Series.single_apply_self]
    exact one_ne_zero
  have hρ : ∀ E, u E ≠ 0 → ρ E ≠ 0 := fun E hE => by
    rw [hS.series, pointAndAux_apply_of_ne_zero hS.liesOn _ hE]
    exact hE
  have hacc : ∀ x : SlotData s κ mark n u w, (x.interaction hτ hρ).Accepted
      (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed := fun x =>
    hS.accepted_dataInteraction (fun r => (x.2 r).2)
      (hS.connected_dataInteraction hpart (fun r => (x.2 r).2) hΓ h1Γ)
  have h1 : ∀ (x : SlotData s κ mark n u w) b,
      labelCount (countLabel ρ τ) b (x.interaction hτ hρ) = 1 :=
    fun _ b => labelCount_dataInteraction b
  have hD : ∀ x : SlotData s κ mark n u w,
      IsSlotData (x.interaction hτ hρ) x.1 (fun r => (x.2 r).1) :=
    fun x => hS.isSlotData_dataInteraction (fun r => (x.2 r).2)
  obtain ⟨b₀⟩ := Switching.nonempty_blocks w
  have hne : ∀ x : SlotData s κ mark n u w, ∃ j, labelCount (countLabel ρ τ) j
      (Execution.rep (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed
        (Execution.mk _ _ _ _ (hacc x))) ≠ 0 :=
    fun x => ⟨b₀, by rw [labelCount_rep, h1]; exact one_ne_zero⟩
  let Ψ : SlotData s κ mark n u w → {c : Execution (countProgramme ρ τ).clause
      (· ∈ (↑F.leaves : Set Sym)) .closed // ∃ j, labelCount (countLabel ρ τ) j
        (Execution.rep (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed c) ≠ 0} :=
    fun x => ⟨Execution.mk _ _ _ _ (hacc x), hne x⟩
  have hinj : Function.Injective Ψ := by
    rintro ⟨hx, cx⟩ ⟨hy, cy⟩ hxy
    obtain ⟨e⟩ := (Execution.mk_eq_mk_iff (hacc _) (hacc _)).1 (congrArg Subtype.val hxy)
    obtain ⟨rfl, hc⟩ :=
      hS.isSlotData_unique (hacc _) (h1 _) ((hD ⟨hx, cx⟩).of_iso e) (hD ⟨hy, cy⟩)
    exact Sigma.ext rfl (heq_of_eq (funext fun r => Subtype.ext (congrFun hc r)))
  have hw : ∀ x, (countProgramme ρ τ).classWeight ↑F.leaves (Ψ x).1 = x.weight := fun x => by
    show (countProgramme ρ τ).classWeight ↑F.leaves (Execution.mk _ _ _ _ (hacc x)) = _
    rw [Programme.classWeight_mk]
    exact hS.groupoidWeight_eq (hacc x) (h1 x)
      (hmain _ (hacc x) ⟨b₀, by rw [h1]; exact one_ne_zero⟩).2 (hD x)
  rw [← tsum_slotData_weight]
  exact ((tsum_congr fun x => (hw x).symm).trans_le (tsum_comp_le_tsum_of_injective hinj
    fun c => (countProgramme ρ τ).classWeight ↑F.leaves c.1)).trans_eq hsum

end Converse

/-! ## Step (f) at the record focus -/

section RecordFocus

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {o : Sym}

/-- **Step (f), the classification and its converse, at the record focus**: for a point `u` of
the type of `F` in the interpretation `A_#^d`, with the marks `d`, terms without variables
different from `c_0 = n`, whose clauses have one literal at each of their leaves (step (b)), form
a partition, and, when they have leaves, have exactly one leaf with the sign `-` (step (e)), and
for any counts `k` of the shapes at the leaves with the sign `-` and any switching `w`:
`Σ_hit ∏_r W(hit⁻¹(r); e_r) = 1`. -/
theorem tsum_slotWeight_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) (atom : Sym → Atom)
    (k : Sym → ℕ) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hneg : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∃ a ∈ E.leafSet, s a = .neg ∧
      ∀ b ∈ E.leafSet, s b = .neg → b = a)
    (w : Switching F) :
    ∑' hit : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks,
      ∏ r, slotWeight u (fun a => d (atom a)) n hit r = 1 := by
  obtain ⟨hκ, -, -⟩ := countKind_facts (F := F) (atom := atom) s hd k
  have hpts := points_countKind (o := o) s hd k hu
  obtain ⟨K₀, -, -, hmain, -, hsum, -⟩ := recordsCount_blockTests hn s w hF hκ hpts
  have hS : SlotHypotheses s (countKind s d atom n k) (fun a => d (atom a)) n u w
      (pointAndAux u (kindAux s (countKind s d atom n k)) w.blocks)
      (fun j : w.blocks => mainClause (kindMain s (countKind s d atom n k)) j.1) :=
    { kind := isMarkKind_countKind s (fun α => (hd α).1) atom n k
      ground := fun a θ => Term.subst_of_vars_eq_nil (hd _).1 θ
      distinct := hF
      liesOn := hlies
      one := hone
      negative := hneg
      series := rfl
      tests := fun _ => rfl }
  exact le_antisymm (hS.tsum_slotWeight_le_one hpart
      (fun δ hδ hj => ⟨(hmain δ hδ hj).2.1, (hmain δ hδ hj).2.2⟩) hsum)
    (one_le_tsum_slotWeight_countPoint hn s hF hd atom k hu hlies hone hneg w)

end RecordFocus

end AtOne

end Contraction
