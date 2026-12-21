import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.HalfWires
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.PlainTerms
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ProofNets

/-!
# The sum of the wires: step (g), second part

Step (g) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6 (label `proofs:thm:rec-tight`), goes on: "Now give the leaf `α*` of each pair
`J`, of the atom `α_m`, the shape `q_{n_J}^{d_m}`, with `n_J ∈ {1, 2}`. The literal of a clause of
`u` at this leaf can be linked only to the main clause that contains `q_{n_J}^{d_m}`, so every
accepted interaction with a literal has a main clause, and one instance of each, by (a); the
others are the clauses of `lf(u)` alone, so `lf(u) = rec(K_0)`. [...] By (a), the residual of an
assignment, the product of the plain terms of its instances, is a variant of `K_0`, which
`rec(K_0) = lf(u)` fixes, whatever the `n_J`. Raising one `n_J` from `1` to `2` adds the plain
terms of one more instance, of any clause with the leaves `J`; so these are empty. Hence
`K_0 = ∅`, `lf(u) = rec(∅) = 0`, and `u = Σ_J w_J`." Its last paragraph begins: "So `u` is the
series of a linking of `F`, with the weight `1` on each wire." This module proves this part of
step (g) and that sentence, with the counts of the module `PlainTerms`. The rest of the last
paragraph, that in the free interpretation the linking is a proof net, is in the module
`UniformNets`.

The shape `q_{n_J}^{d_m}` is the leaf part of the counts `k` of the module `NegativeLeaves`
(`countKind`), with `n_J = k j + 1` at the leaf `j` of `J` with the sign `-`. The proof departs
from the paper's at one point: it does not show `lf(u) = rec(K_0)`. That `K_0` does not depend
on the counts follows instead from step (a), which gives `rec(K_0)` as the execution of `u` with
the auxiliary clauses (`recordsCount_blockTests`): these do not depend on the counts
(`kindAux_countKind`), and `rec` is injective (`recordSeries_injective`). Then `lf(u) = 0`
follows from `K_0 = ∅`: a clause of `u` without literals would add a class of positive weight to
that execution, which is `rec(∅) = 0` (`execution_ne_zero_of_free`, `recordSeries_one`).

* **The plain terms of `K_0`** (`plainCount_residual_countPoint`): for counts `0` and `1` and a
  choice of a clause `C a` of `u` with the leaf `a` at each leaf `a`, the data of `C`
  (`exists_wireData`) give an accepted interaction with a main clause
  (`SlotHypotheses.accepted_dataInteraction`), whose residual is `K_0` by step (a). Its plain
  terms are those of its instances (`countPlain_resolventWith`), that is, of the clauses at the
  slots (`SlotHypotheses.sum_countPlain_eq`), where `C a` comes `k a + 1` times for each leaf `a`
  with the sign `-` (`card_slot_symbol_eq_countKind`, `sum_slot_symbol`).
* **`K_0 = ∅` and `lf(u) = 0`** (`emptyResidual_countPoint`): comparing the counts `0` with the
  count `1` at the leaf `j` with the sign `-` of a clause `E` with literals shows that `E` has no
  plain terms; so `K_0`, without literals by step (a), is empty
  (`Configuration.eq_one_of_plainCount_eq_zero`), for all counts and switchings.
* **`u = Σ_J w_J`** (`eq_pairWire`, `pairWire_injective`, `exists_linking`,
  `linkingSeries_countPoint`): a wire without plain terms is the wire `w_J` of its pair `J`, and
  with `ω_J = 1` it weighs `1`; so `u` is the series of a linking of `F` (`IsLinking`,
  `linkingSeries`).
* **Uniform points** (`linkingSeries_uniform`, `linkingSeries_tight`): a uniform point is the
  series of a linking of `F`, for a class with the three interpretations of `isWire_uniform`, and
  for the tight interpretations.

Core declarations used: `Literal`, `Item.literal`, `Item.rename`, `Item.subst`, `Literal.subst`
(from `Interactions.Literals`); `Sign` (from `Interactions.Sign`); `Term`, `Term.subst` (from
`Terms.Term`); `Term.vars` (from `Interactions.Renaming`); `Term.subst_of_vars_eq_nil` (from
`Interactions.LinkEnds`); `Interaction` (from `Interactions.Interaction`);
`Interaction.resolvent` (from `Interactions.Solvability`); `Interaction.Accepted` (from
`Execution.Completion`); `Execution`, `Execution.mk`, `Execution.rep`, `Execution.rep_accepted`
(from `Execution.Execution`); `Interaction.capped_accepted`, `Interaction.mem_capped_instances`
(from `Execution.Caps`).
Package declarations used: `isPlain`, `countPlain`, `Configuration.plainCount`,
`Configuration.plainCount_mk`, `Configuration.plainCount_prod`,
`Configuration.eq_one_of_plainCount_eq_zero`, `countPlain_resolventWith` (from `PlainTerms`);
`isWire_uniform`, `isWire_tight` (from `HalfWires`); `spareInterpretation` (from
`SpareClauses`); `IsWire`, `numeral`, `vars_numeral`, `Slot.symbol_mem_leaves`,
`exists_slot_mark`, `exists_slot_zero`, `slot_eq_of_count_eq_zero`,
`slot_eq_or_eq_of_count_eq_one` (from `Wires`); `SlotHypotheses.accepted_dataInteraction`,
`SlotHypotheses.connected_dataInteraction`, `SlotHypotheses.isSlotData_dataInteraction`,
`labelCount_dataInteraction` (from `SlotInteractions`); `Configuration.symbol_mem_leafSet`,
`leafSet_eq_of_mem`, `card_slot_symbol_le_countKind`, `count_le_card_slot`, `le_count_mainBlock`
(from `PartWeights`); `Slot`, `Slot.literal`, `Slot.sign_literal`, `PosLeaf`, `SlotClause`,
`SlotHypotheses`, `SlotRole`, `HasRole`, `IsSlotData`, `IsSlotData.getElem?_of_isPoint`,
`SlotHypotheses.getElem?_of_isMain`, `SlotHypotheses.exists_isPoint`,
`SlotHypotheses.roleAssignment`, `slotTarget`, `slotTarget_of_eq`, `slotTarget_of_hit`,
`slotTarget_of_ne`, `isMarkKind_countKind`, `pointAndAux_apply_of_ne_zero` (from `Slots`);
`countKind`, `countKind_facts`, `points_countKind` (from `NegativeLeaves`); `LeafKind`, `kindMain`,
`kindAux` (from `RecordedBlockTests`); `pointAndAux`, `mainClause`, `shapeInterpretation`,
`shapeInterpretation_mem`, `recordsCount_blockTests` (from `UniformRecords`); `CountIndex`,
`countLabel`, `countProgramme` (from `RecordsCount`); `labelCount`, `Series.single_apply_self`,
`Series.single_apply_of_ne` (from `LabelledClasses`); `Configuration.literalCount`,
`Configuration.literalCount_eq_countAt_out`, `countAt`, `exists_getElem?_of_countAt_pos`,
`countProgramme_clause`, `Switching.exists_mem_blocks`, `Switching.leftmost` (from `LeafLinks`);
`Switching.nonempty_blocks` (from `UniformChoices`); `Configuration.leafSet`,
`leafPartition_freePoint` (from `LeafPartition`); `partWeight` (from `Choices`); `pairWire`,
`heads_pairWire`, `linkingSeries`, `IsLinking` (from `ProofNets`); `signedShape` (from
`ShapeTests`); `markShape` (from `LeafFacts`); `leafGenerators`, `Interpretation`,
`uniformPoints`, `tightInterpretations` (from `Interpretations`); `Formula.points` (from
`BlockTests`); `Formula`, `Formula.leaves`, `Formula.DistinctLeaves`, `Switching`,
`Switching.blocks` (from `Switchings`); `signedOn` (from `InterfacePolars`); `RecAccepts`,
`recordSeries_injective` (from `AtomTests`); `recordSeries`, `recordSeries_one` (from
`Records`); `Series.literalFree` (from `AtOne.Scalars`); `Series`, `Series.LiesOn`,
`Series.execution`, `Series.programme`, `Programme.residual`, `Programme.classWeight`,
`Programme.classWeight_mk`, `Configuration.out`, `Configuration.mk_out`, `Configuration.heads`
(from `AtOne.Series`); `groupoidWeight`, `interactionWeight` (from
`Execution.Weighted.Weights`); `ListFree`, `Configuration.Free`, `Configuration.free_mk` (from
`ConfigurationAlgebra.Algebra`); `Configuration`, `Configuration.mk`, `Configuration.mk_perm`,
`Configuration.mk_eq_mk` (from `ConfigurationAlgebra.Configuration`).
-/

namespace Contraction

open TranscendentalSyntax

universe u v

variable {Sym : Type u}

/-- The plain terms of a configuration are those of its chosen list. -/
theorem Configuration.plainCount_eq_countPlain_out (E : Configuration Sym) :
    E.plainCount = countPlain (Configuration.out E) := by
  conv_lhs => rw [← Configuration.mk_out E]
  rfl

namespace AtOne

variable [DecidableEq Sym]

/-! ## The leaf parts -/

omit [DecidableEq Sym] in
/-- **The auxiliary clauses do not depend on the counts.** -/
theorem kindAux_countKind {Atom : Type v} (s : Sym → Sign) (d : Atom → Term Sym)
    (atom : Sym → Atom) (n : Sym) (k k' : Sym → ℕ) :
    kindAux s (countKind s d atom n k) = kindAux s (countKind s d atom n k') := by
  funext a
  unfold kindAux countKind
  split_ifs <;> rfl

omit [DecidableEq Sym] in
/-- **A leaf part has no plain terms.** -/
theorem plainCount_kindMain (s : Sym → Sign) (κ : Sym → LeafKind Sym) (a : Sym) :
    (kindMain s κ a).plainCount = 0 := by
  unfold kindMain
  cases κ a with
  | single _ _ => rfl
  | count _ _ => rfl
  | polarSingle _ => rfl
  | polarCount t₀ t₁ k =>
    rw [Configuration.plainCount_mk, countPlain, signedShape, List.countP_map]
    exact List.countP_eq_zero.2 fun _ _ => by simp [isPlain]

/-! ## The slots at a leaf -/

section SlotCounts

variable {s : Sym → Sign} {F : Formula Sym} {w : Switching F} {Atom : Type v}
  {d : Atom → Term Sym} {atom : Sym → Atom} {n : Sym} {k : Sym → ℕ}

/-- **At a leaf with the sign `-`, the slots for the counts `k` number exactly `k + 1`**: one at
the mark and `k` at `c_0`. -/
theorem card_slot_symbol_eq_countKind (hF : F.DistinctLeaves)
    (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {a : Sym} (ha : a ∈ F.leaves)
    (hs : s a = .neg) :
    (Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
      r.literal.symbol = a).card = k a + 1 := by
  classical
  refine le_antisymm (card_slot_symbol_le_countKind hF a) ?_
  obtain ⟨B, hB, haB⟩ := Switching.exists_mem_blocks w ha
  have h₁ := le_count_mainBlock (s := s) (atom := atom) (n := n) (k := k)
    (fun α => (hd α).1) haB hs
  have h₂ := count_le_card_slot (κ := countKind s d atom n k) hB
    (x := ⟨.pos, a, .symbol n⟩) hs
  have h₃ := count_le_card_slot (κ := countKind s d atom n k) hB
    (x := ⟨.pos, a, d (atom a)⟩) hs
  have hdisj : Disjoint
      (Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
        r.literal = ⟨.pos, a, .symbol n⟩)
      (Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
        r.literal = ⟨.pos, a, d (atom a)⟩) := by
    refine Finset.disjoint_filter.2 fun r _ h h' => (hd (atom a)).2 ?_
    rw [h] at h'
    exact (congrArg Literal.arg h').symm
  have hsub : (Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
        r.literal = ⟨.pos, a, .symbol n⟩) ∪
      (Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
        r.literal = ⟨.pos, a, d (atom a)⟩) ⊆
      Finset.univ.filter fun r : Slot s (countKind s d atom n k) w.blocks =>
        r.literal.symbol = a := by
    intro r hr
    rcases Finset.mem_union.1 hr with hr | hr <;>
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [(Finset.mem_filter.1 hr).2]⟩
  calc k a + 1 ≤ _ + _ := add_le_add (h₁.1.trans h₂) (h₁.2.trans h₃)
    _ = _ := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- **A sum over the slots, through their leaves**: each leaf `a` with the sign `-` counts
`k a + 1` times. -/
theorem sum_slot_symbol (hF : F.DistinctLeaves) (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n)
    (f : Sym → ℕ) :
    ∑ r : Slot s (countKind s d atom n k) w.blocks, f r.literal.symbol =
      ∑ a ∈ F.leaves.filter (fun a => s a = .neg), (k a + 1) * f a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := F.leaves.filter (fun a => s a = .neg))
    (g := fun r : Slot s (countKind s d atom n k) w.blocks => r.literal.symbol)
    (fun r _ => Finset.mem_filter.2 ⟨Slot.symbol_mem_leaves hF r, r.sign_literal⟩)]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨haF, hs⟩ := Finset.mem_filter.1 ha
  rw [Finset.sum_congr rfl fun r hr => congrArg f (Finset.mem_filter.1 hr).2, Finset.sum_const,
    smul_eq_mul, card_slot_symbol_eq_countKind hF hd haF hs]

end SlotCounts

/-! ## The plain terms of the interactions with a main clause -/

section RoleCounts

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {mark : Sym → Term Sym} {n : Sym}
  {u : Series Sym} {F : Formula Sym} {w : Switching F} {ρ : Series Sym}
  {τ : w.blocks → Series Sym} {δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
  {hit : PosLeaf s F.leaves → Slot s κ w.blocks} {clause : Slot s κ w.blocks → Configuration Sym}

omit [DecidableEq Sym] in
/-- **The plain terms of a role**: those of the clause at a slot, none for a main or auxiliary
clause. -/
def rolePlainCount (clause : Slot s κ w.blocks → Configuration Sym) :
    SlotRole w.blocks (Slot s κ w.blocks) Sym → ℕ
  | .main _ => 0
  | .point r => (clause r).plainCount
  | .aux _ _ => 0

/-- **The plain terms of an instance are those of its role.** -/
theorem SlotHypotheses.countPlain_eq_rolePlainCount (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause) {m : ℕ}
    {i : CountIndex ρ τ} (hi : δ.instances[m]? = some i)
    {x : SlotRole w.blocks (Slot s κ w.blocks) Sym} (hm : HasRole s κ n δ m x) :
    countPlain ((countProgramme ρ τ).clause i) = rolePlainCount clause x := by
  rw [countProgramme_clause, ← Configuration.plainCount_eq_countPlain_out]
  cases x with
  | main b =>
    obtain ⟨hE, hi'⟩ := hS.getElem?_of_isMain hm
    rw [hi', Option.some.injEq] at hi
    subst hi
    show (∏ i ∈ b.1, kindMain s κ i).plainCount = 0
    rw [Configuration.plainCount_prod]
    exact Finset.sum_eq_zero fun a _ => plainCount_kindMain s κ a
  | point r =>
    obtain ⟨hE, hi'⟩ := hD.getElem?_of_isPoint hδ h1 hm
    rw [hi', Option.some.injEq] at hi
    subst hi
    rfl
  | aux r a =>
    obtain ⟨⟨hE, hi'⟩, -⟩ := hm
    rw [hi', Option.some.injEq] at hi
    subst hi
    rfl

/-- **The plain terms of the instances are those of the clauses at the slots**: the main and
auxiliary clauses have none, and there is one instance at each slot. -/
theorem SlotHypotheses.sum_countPlain_eq (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause) :
    (δ.instances.map fun i => countPlain ((countProgramme ρ τ).clause i)).sum =
      ∑ r, (clause r).plainCount := by
  classical
  have hr := hS.roleAssignment hδ h1
  choose role hrole using fun i : Fin δ.instances.length => hr.exists_role i i.2
  have hw : ∀ i : Fin δ.instances.length,
      countPlain ((countProgramme ρ τ).clause δ.instances[i.1]) =
        rolePlainCount clause (role i) := fun i =>
    hS.countPlain_eq_rolePlainCount hδ h1 hD (List.getElem?_eq_getElem i.2) (hrole i)
  choose pt hpt' using hS.exists_isPoint hδ h1
  have hpt : ∀ r, HasRole s κ n δ (pt r) (.point r) := hpt'
  have hlt : ∀ r, pt r < δ.instances.length := fun r => hr.lt _ _ (hpt r)
  have hsub : ∑ i, rolePlainCount clause (role i) =
      ∑ i ∈ Finset.univ.filter (fun i => ∃ r, role i = .point r),
        rolePlainCount clause (role i) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
    cases h : role i with
    | main b => rfl
    | point r => exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, r, h⟩) hi
    | aux r a => rfl
  have hbij : ∑ r, (clause r).plainCount =
      ∑ i ∈ Finset.univ.filter (fun i => ∃ r, role i = .point r),
        rolePlainCount clause (role i) := by
    refine Finset.sum_bij (fun r _ => ⟨pt r, hlt r⟩) (fun r _ => ?_) (fun r₁ _ r₂ _ h => ?_)
      (fun i hi => ?_) (fun r _ => ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, r, hr.unique _ _ _ (hrole _) (hpt r)⟩
    · have h' : pt r₁ = pt r₂ := congrArg Fin.val h
      have h₂ := hpt r₂
      rw [← h'] at h₂
      exact SlotRole.point.inj (hr.unique _ _ _ (hpt r₁) h₂)
    · obtain ⟨-, r, hri⟩ := Finset.mem_filter.1 hi
      have hri' : HasRole s κ n δ i (.point r) := hri ▸ hrole i
      exact ⟨r, Finset.mem_univ _, Fin.ext (hr.injective _ _ _ (hpt r) hri')⟩
    · show (clause r).plainCount = rolePlainCount clause (role ⟨pt r, hlt r⟩)
      rw [hr.unique _ _ _ (hrole _) (hpt r)]
      rfl
  rw [← Fin.sum_univ_fun_getElem, Finset.sum_congr rfl fun i _ => hw i, hsub, ← hbij]

end RoleCounts

/-! ## Wires -/

section WireFacts

variable {Atom : Type v} {s : Sym → Sign} {atom : Sym → Atom}

/-- **The leaves of a wire** are its two ends. -/
theorem mem_leafSet_of_wire {E : Configuration Sym} {i j : Sym} {y : ℕ}
    (hx : ∀ x : Literal Sym, Item.literal x ∈ Configuration.out E ↔
      x = ⟨.pos, i, .var y⟩ ∨ x = ⟨.neg, j, .var y⟩) {a : Sym} :
    a ∈ E.leafSet ↔ a = i ∨ a = j := by
  constructor
  · intro ha
    obtain ⟨q, x, hq, hxa⟩ := exists_getElem?_of_countAt_pos (a := a) (L := Configuration.out E)
      (by rw [← Configuration.literalCount_eq_countAt_out]; exact ha)
    rcases (hx x).1 (List.mem_of_getElem? hq) with rfl | rfl
    · exact Or.inl hxa.symm
    · exact Or.inr hxa.symm
  · rintro (rfl | rfl)
    · exact Configuration.symbol_mem_leafSet ((hx _).2 (Or.inl rfl))
    · exact Configuration.symbol_mem_leafSet ((hx _).2 (Or.inr rfl))

/-- **A wire has exactly one leaf with the sign `-`.** -/
theorem IsWire.negative {E : Configuration Sym} (h : IsWire s atom E) :
    ∃ a ∈ E.leafSet, s a = .neg ∧ ∀ b ∈ E.leafSet, s b = .neg → b = a := by
  obtain ⟨i, j, y, hi, hj, -, -, -, hx⟩ := h
  refine ⟨j, (mem_leafSet_of_wire hx).2 (Or.inr rfl), hj, fun b hb hsb => ?_⟩
  rcases (mem_leafSet_of_wire hx).1 hb with rfl | rfl
  · rw [hi] at hsb
    cases hsb
  · rfl

end WireFacts

/-! ## The data of a choice of clauses -/

section WireData

variable {s : Sym → Sign} {F : Formula Sym} {w : Switching F} {Atom : Type v}
  {d : Atom → Term Sym} {atom : Sym → Atom} {n : Sym} {k : Sym → ℕ} {u : Series Sym}

/-- **Data for a choice of clauses**: when the clauses of `u` with literals are wires of one atom
that form a partition, and the counts are `0` or `1`, a choice of a clause `C a` with the leaf `a`
at each leaf gives valid data, with the clause `C` of the leaf of each slot. Each leaf with the
sign `+` goes to the slot of the mark of the other end of its wire; the clause at a slot at `c_0`
then matches `c_0` at both of its ends. -/
theorem exists_wireData (hF : F.DistinctLeaves) (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n)
    (hk : ∀ a, k a ≤ 1) (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hwire : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → IsWire s atom E)
    {C : Sym → Configuration Sym} (hC : ∀ a ∈ F.leaves, u (C a) ≠ 0 ∧ a ∈ (C a).leafSet) :
    ∃ hit : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks,
      ∀ r, SlotClause u (fun a => d (atom a)) n hit r (C r.literal.symbol) := by
  have hmark : ∀ i : PosLeaf s F.leaves, ∃ r : Slot s (countKind s d atom n k) w.blocks,
      r.literal.symbol ∈ (C i.1).leafSet ∧ r.literal.arg = d (atom r.literal.symbol) := by
    intro i
    obtain ⟨hCi, hiC⟩ := hC i.1 i.2.1
    obtain ⟨i', j, y, -, hj, -, -, -, hx⟩ := hwire _ hCi ⟨_, hiC⟩
    have hjC : j ∈ (C i.1).leafSet := (mem_leafSet_of_wire hx).2 (Or.inr rfl)
    obtain ⟨r, hr⟩ := exists_slot_mark (w := w) (k := k) (atom := atom) (n := n)
      (fun α => (hd α).1) (hsub _ hCi hjC) hj
    exact ⟨r, by rw [hr]; exact hjC, by rw [hr]⟩
  choose hit hhit using hmark
  refine ⟨hit, fun r => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, r.literal.symbol = b := ⟨_, rfl⟩
  have hbF : b ∈ F.leaves := hb ▸ Slot.symbol_mem_leaves hF r
  have hbs : s b = .neg := hb ▸ r.sign_literal
  obtain ⟨hCb, hbC⟩ := hC b hbF
  obtain ⟨i', j', y, hi', hj', hatom, -, -, hx⟩ := hwire _ hCb ⟨_, hbC⟩
  have hbj : b = j' := by
    rcases (mem_leafSet_of_wire hx).1 hbC with h | h
    · rw [h, hi'] at hbs
      cases hbs
    · exact h
  have hi'C : i' ∈ (C b).leafSet := (mem_leafSet_of_wire hx).2 (Or.inl rfl)
  have hi'F : i' ∈ F.leaves := hsub _ hCb hi'C
  rw [hb]
  refine ⟨hCb, by rw [hb]; exact hbC, fun a ha => ?_, fun _ => r.literal.arg, fun x hx' => ?_⟩
  · have h₁ := (hhit a).1
    rw [ha, hb] at h₁
    rw [← leafSet_eq_of_mem hpart (hC a.1 a.2.1).1 hCb h₁ hbC]
    exact (hC a.1 a.2.1).2
  · rcases (hx x).1 hx' with rfl | rfl
    · show r.literal.arg = slotTarget _ n hit r i'
      by_cases hh : hit ⟨i', hi'F, hi'⟩ = r
      · rw [slotTarget_of_hit ⟨hi'F, hi'⟩ hh]
        have h₂ := (hhit ⟨i', hi'F, hi'⟩).2
        rw [hh, hb, hbj] at h₂
        rw [h₂, hatom]
      · rw [slotTarget_of_ne ⟨hi'F, hi'⟩ hh]
        have h₁ := (hhit ⟨i', hi'F, hi'⟩).1
        rw [leafSet_eq_of_mem hpart (hC i' hi'F).1 hCb (hC i' hi'F).2 hi'C] at h₁
        have hr'b : (hit ⟨i', hi'F, hi'⟩).literal.symbol = b := by
          rcases (mem_leafSet_of_wire hx).1 h₁ with h | h
          · have h' := (hit ⟨i', hi'F, hi'⟩).sign_literal
            rw [h, hi'] at h'
            cases h'
          · rw [h, hbj]
        have hr'arg : (hit ⟨i', hi'F, hi'⟩).literal.arg = d (atom b) := by
          rw [(hhit _).2, hr'b]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hk b) with h0 | h1
        · exact absurd (slot_eq_of_count_eq_zero hF h0 hr'b hb) hh
        · obtain ⟨r₂, hr₂⟩ := exists_slot_zero (w := w) (k := k) (atom := atom) (n := n)
            (fun α => (hd α).1) hbF hbs (by omega)
          have hne : hit ⟨i', hi'F, hi'⟩ ≠ r₂ := fun e => (hd (atom b)).2 (by
            rw [← hr'arg, e, hr₂])
          rcases slot_eq_or_eq_of_count_eq_one hF h1 hr'b (by rw [hr₂]) hne hb with e | e
          · exact absurd e.symm hh
          · rw [e, hr₂]
    · show r.literal.arg = slotTarget _ n hit r j'
      rw [slotTarget_of_eq (by rw [hb, hbj])]

end WireData

/-! ## Clauses without literals -/

/-- **A clause without literals reaches the execution**: alone, it is an accepted interaction of a
positive weight. -/
theorem execution_ne_zero_of_free {x : Series Sym} {R : Set Sym} {E : Configuration Sym}
    (hE : x E ≠ 0) (hfree : E.Free Set.univ) : x.execution R ≠ 0 := by
  classical
  have hL : ListFree Set.univ (Configuration.out E) := by
    rw [← Configuration.free_mk, Configuration.mk_out]
    exact hfree
  have hlit : ∀ (q : ℕ) (a : Literal Sym), (x.programme.clause E)[q]? = some (.literal a) →
      False := fun q a hq => hL _ (List.mem_of_getElem? hq) (Set.mem_univ a.symbol)
  have hacc := Interaction.capped_accepted (P := x.programme.clause) (e := E) (cap := fun _ => E)
    (A := (· ∈ R)) .closed (fun q a hq => (hlit q a hq).elim) (fun q a hq => (hlit q a hq).elim)
    (fun q a hq => (hlit q a hq).elim)
  have hw : x.programme.classWeight R (Execution.mk _ _ _ _ hacc) ≠ 0 := by
    rw [Programme.classWeight_mk, groupoidWeight, interactionWeight]
    refine (ENNReal.div_pos ?_ (ENNReal.natCast_ne_top _)).ne'
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨i, hi, hi0⟩ := List.mem_map.1 h0
    rcases Interaction.mem_capped_instances hi with rfl | ⟨q, -, rfl⟩
    · exact hE hi0
    · exact hE hi0
  intro h
  have e := congrFun h (x.programme.residual R (Execution.mk _ _ _ _ hacc))
  exact hw (tsum_eq_zero_iff.1 e ⟨_, rfl⟩)

/-! ## The series of a linking -/

/-- **A wire without plain terms is the wire of its pair** `[i^+(y), j^-(y)]`. -/
theorem eq_pairWire {E : Configuration Sym} {i j : Sym} {y : ℕ}
    (hci : E.literalCount i = 1) (hcj : E.literalCount j = 1)
    (hx : ∀ x : Literal Sym, Item.literal x ∈ Configuration.out E ↔
      x = ⟨.pos, i, .var y⟩ ∨ x = ⟨.neg, j, .var y⟩)
    (hplain : E.plainCount = 0) : E = pairWire (i, j) := by
  classical
  have hmem : ∀ z, z ∈ Configuration.out E ↔
      z = .literal ⟨.pos, i, .var y⟩ ∨ z = .literal ⟨.neg, j, .var y⟩ := by
    intro z
    cases z with
    | term t =>
      refine ⟨fun hz => ?_, fun hz => by rcases hz with h | h <;> cases h⟩
      rw [Configuration.plainCount_eq_countPlain_out, countPlain, List.countP_eq_zero] at hplain
      exact absurd rfl (hplain _ hz)
    | literal x =>
      rw [hx x]
      simp only [Item.literal.injEq]
  have hle : ∀ (x : Literal Sym) (a : Sym), x.symbol = a → E.literalCount a = 1 →
      (Configuration.out E).count (.literal x) ≤ 1 := by
    intro x a hxa ha
    rw [Configuration.literalCount_eq_countAt_out] at ha
    rw [← ha, countAt, List.count]
    refine List.countP_mono_left fun z _ hz => ?_
    rw [beq_iff_eq] at hz
    subst hz
    simp [hxa]
  have hnodup : (Configuration.out E).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro z
    by_cases hz : z ∈ Configuration.out E
    · rcases (hmem z).1 hz with rfl | rfl
      · exact hle _ i rfl hci
      · exact hle _ j rfl hcj
    · rw [List.count_eq_zero_of_not_mem hz]
      exact zero_le_one
  have hperm : (Configuration.out E).Perm
      [.literal ⟨.pos, i, .var y⟩, .literal ⟨.neg, j, .var y⟩] := by
    refine (List.perm_ext_iff_of_nodup hnodup ?_).2 fun z => ?_
    · simp
    · rw [hmem z]
      simp
  rw [← Configuration.mk_out E, Configuration.mk_perm hperm, pairWire, Configuration.mk_eq_mk]
  refine ⟨Equiv.swap y 0, ?_⟩
  simp [Item.rename, Item.subst, Literal.subst, Term.subst, Equiv.swap_apply_left]

omit [DecidableEq Sym] in
/-- **The wire of a pair gives the pair.** -/
theorem pairWire_injective : Function.Injective (pairWire (Sym := Sym)) := by
  intro p p' h
  have h₁ : (Sign.pos, p.1) ∈ (pairWire p').heads := by
    rw [← h, heads_pairWire]
    exact Set.mem_insert _ _
  have h₂ : (Sign.neg, p.2) ∈ (pairWire p').heads := by
    rw [← h, heads_pairWire]
    exact Set.mem_insert_of_mem _ rfl
  rw [heads_pairWire] at h₁ h₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq,
    false_and, or_false, true_and, false_or] at h₁ h₂
  exact Prod.ext h₁ h₂

/-- **The series of a linking** (the theorem "Tight types at F_rec" (LOG-154), last paragraph,
first sentence): when every clause of `u` has literals, is a wire of one atom without plain terms
whose leaves weigh `1`, and the leaves of the clauses form a partition of the leaves of `F`, then
`u` is the series of a linking of `F`, with the weight `1` on each wire. -/
theorem exists_linking {Atom : Type v} {s : Sym → Sign} {atom : Sym → Atom} {F : Formula Sym}
    {u : Series Sym} (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hcover : ∀ a ∈ F.leaves, ∃ E, u E ≠ 0 ∧ a ∈ E.leafSet)
    (hne : ∀ E, u E ≠ 0 → E.leafSet.Nonempty)
    (hwire : ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      IsWire s atom E ∧ E.plainCount = 0 ∧ partWeight u E.leafSet = 1) :
    ∃ L : Finset (Sym × Sym), IsLinking atom s F.leaves L ∧ u = linkingSeries L := by
  classical
  have hpair : ∀ E, u E ≠ 0 → ∃ i j, s i = .pos ∧ s j = .neg ∧ atom i = atom j ∧
      i ∈ F.leaves ∧ j ∈ F.leaves ∧ (∀ a, a ∈ E.leafSet ↔ a = i ∨ a = j) ∧
      E = pairWire (i, j) := by
    intro E hE
    obtain ⟨⟨i, j, y, hi, hj, hij, hci, hcj, hx⟩, hplain, -⟩ := hwire E hE (hne E hE)
    have hmem := fun a => mem_leafSet_of_wire (a := a) hx
    exact ⟨i, j, hi, hj, hij, hsub E hE ((hmem i).2 (Or.inl rfl)),
      hsub E hE ((hmem j).2 (Or.inr rfl)), hmem, eq_pairWire hci hcj hx hplain⟩
  have hpair_eq : ∀ {i j i' j' : Sym}, s i = .pos → s j = .neg → s i' = .pos → s j' = .neg →
      (∀ a, a = i ∨ a = j ↔ a = i' ∨ a = j') → i = i' ∧ j = j' := by
    intro i j i' j' hi hj hi' hj' h
    constructor
    · rcases (h i).1 (Or.inl rfl) with e | e
      · exact e
      · rw [e, hj'] at hi
        cases hi
    · rcases (h j).1 (Or.inr rfl) with e | e
      · rw [e, hi'] at hj
        cases hj
      · exact e
  let L := (F.leaves ×ˢ F.leaves).filter fun p => u (pairWire p) ≠ 0
  have hL : ∀ p ∈ L, s p.1 = .pos ∧ s p.2 = .neg ∧ atom p.1 = atom p.2 ∧
      (∀ a, a ∈ (pairWire p).leafSet ↔ a = p.1 ∨ a = p.2) := by
    intro p hp
    obtain ⟨i, j, hi, hj, hij, -, -, hmem, e⟩ := hpair _ (Finset.mem_filter.1 hp).2
    obtain rfl := pairWire_injective e
    exact ⟨hi, hj, hij, hmem⟩
  have hweight : ∀ E, u E ≠ 0 → u E = 1 := by
    intro E hE
    obtain ⟨-, -, hw⟩ := hwire E hE (hne E hE)
    obtain ⟨i, j, hi, hj, -, -, -, hmem, eE⟩ := hpair E hE
    have hzero : ∀ E' : {E' : Configuration Sym // E'.leafSet = E.leafSet},
        E' ≠ ⟨E, rfl⟩ → u E'.1 = 0 := by
      intro E' hE'
      by_contra hu'
      obtain ⟨i', j', hi', hj', -, -, -, hmem', e'⟩ := hpair E'.1 hu'
      obtain ⟨rfl, rfl⟩ := hpair_eq hi hj hi' hj' fun a => by rw [← hmem, ← E'.2, hmem']
      exact hE' (Subtype.ext (e'.trans eE.symm))
    rw [← hw, partWeight, tsum_eq_single _ hzero]
  refine ⟨L, ⟨fun p hp => (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1,
    fun p hp => (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2,
    fun p hp => (hL p hp).1, fun p hp => (hL p hp).2.1, fun p hp => (hL p hp).2.2.1,
    fun a ha => ?_⟩, funext fun E => ?_⟩
  · obtain ⟨E, hE, haE⟩ := hcover a ha
    obtain ⟨i, j, hi, hj, -, hiF, hjF, hmem, e⟩ := hpair E hE
    refine ⟨(i, j), ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hiF, hjF⟩, e ▸ hE⟩, ?_⟩, ?_⟩
    · rcases (hmem a).1 haE with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro p ⟨hp, hpa⟩
      obtain ⟨hp1, hp2, -, hmemp⟩ := hL p hp
      have hapw : a ∈ (pairWire p).leafSet := (hmemp a).2 (hpa.imp Eq.symm Eq.symm)
      have hset := leafSet_eq_of_mem hpart (Finset.mem_filter.1 hp).2 hE hapw haE
      obtain ⟨e1, e2⟩ := hpair_eq hp1 hp2 hi hj fun b => by rw [← hmemp, hset, hmem]
      exact Prod.ext e1 e2
  · rw [linkingSeries, Finset.sum_apply]
    by_cases hE : u E = 0
    · rw [hE]
      refine (Finset.sum_eq_zero fun p hp => Series.single_apply_of_ne _ fun e => ?_).symm
      exact (Finset.mem_filter.1 hp).2 (e ▸ hE)
    · obtain ⟨i, j, -, -, -, hiF, hjF, -, e⟩ := hpair E hE
      rw [hweight E hE, Finset.sum_eq_single (i, j)
        (fun p _ hp => Series.single_apply_of_ne _ fun e' =>
          hp (pairWire_injective (e'.symm.trans e)))
        (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hiF, hjF⟩, e ▸ hE⟩) h),
        e, Series.single_apply_self]

/-! ## Step (g), second part, at the record focus -/

section RecordFocus

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {o : Sym}

/-- **The plain terms of `K₀`** (step (g) of the proof of the theorem "Tight types at F_rec"
(LOG-154)): for counts `0` and `1` at the leaves with the sign `-`, any switching, and any choice
of a clause `C a` with the leaf `a` at each leaf, `K₀` has as many plain terms as the clauses
`C a` at the leaves `a` with the sign `-`, each counted `k a + 1` times. The interaction of the
data of `C` (`exists_wireData`) is accepted and has a main clause, so its residual is `K₀`; its
plain terms are those of its instances (`countPlain_resolventWith`), which are those of the
clauses at the slots (`SlotHypotheses.sum_countPlain_eq`). -/
theorem plainCount_residual_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {atom : Sym → Atom}
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hwire : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → IsWire s atom E)
    {k : Sym → ℕ} (hk : ∀ a, k a ≤ 1) (w : Switching F)
    {C : Sym → Configuration Sym} (hC : ∀ a ∈ F.leaves, u (C a) ≠ 0 ∧ a ∈ (C a).leafSet)
    {K₀ : Configuration Sym}
    (hK₀ : (pointAndAux u (kindAux s (countKind s d atom n k)) w.blocks).execution ↑F.leaves =
      recordSeries m K₀) :
    K₀.plainCount = ∑ a ∈ F.leaves.filter (fun a => s a = .neg), (k a + 1) * (C a).plainCount := by
  obtain ⟨hκ, -, -⟩ := countKind_facts (F := F) (atom := atom) s hd k
  have hpts := points_countKind (o := o) s hd k hu
  obtain ⟨K₁, -, -, hmain, -, hsum, hexec, -⟩ := recordsCount_blockTests hn s w hF hκ hpts
  obtain rfl : K₀ = K₁ := recordSeries_injective m (hK₀.symm.trans hexec)
  have hS : SlotHypotheses s (countKind s d atom n k) (fun a => d (atom a)) n u w
      (pointAndAux u (kindAux s (countKind s d atom n k)) w.blocks)
      (fun j : w.blocks => mainClause (kindMain s (countKind s d atom n k)) j.1) :=
    { kind := isMarkKind_countKind s (fun α => (hd α).1) atom n k
      ground := fun a θ => Term.subst_of_vars_eq_nil (hd _).1 θ
      distinct := hF
      liesOn := hlies
      one := hone
      negative := fun E hE hne => (hwire E hE hne).negative
      series := rfl
      tests := fun _ => rfl }
  obtain ⟨c₀⟩ : Nonempty {c : Execution (countProgramme
      (pointAndAux u (kindAux s (countKind s d atom n k)) w.blocks)
      fun j : w.blocks => mainClause (kindMain s (countKind s d atom n k)) j.1).clause
        (· ∈ (↑F.leaves : Set Sym)) .closed // ∃ j, labelCount (countLabel
          (pointAndAux u (kindAux s (countKind s d atom n k)) w.blocks)
          fun j : w.blocks => mainClause (kindMain s (countKind s d atom n k)) j.1) j
        (Execution.rep (countProgramme
          (pointAndAux u (kindAux s (countKind s d atom n k)) w.blocks)
          fun j : w.blocks => mainClause (kindMain s (countKind s d atom n k)) j.1).clause
            (· ∈ (↑F.leaves : Set Sym)) .closed c) ≠ 0} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [tsum_empty] at hsum
    exact zero_ne_one hsum
  have hΓ := Execution.rep_accepted _ _ _ c₀.1
  have h1Γ := (hmain _ hΓ c₀.2).2.1
  obtain ⟨hit, hcl⟩ := exists_wireData (w := w) hF hd hk hsub hpart hwire hC
  have hτ : ∀ b : w.blocks, mainClause (kindMain s (countKind s d atom n k)) b.1
      (∏ i ∈ b.1, kindMain s (countKind s d atom n k) i) ≠ 0 := fun b => by
    rw [mainClause, Series.single_apply_self]
    exact one_ne_zero
  have hρ : ∀ r : Slot s (countKind s d atom n k) w.blocks,
      pointAndAux u (kindAux s (countKind s d atom n k)) w.blocks
        (C r.literal.symbol) ≠ 0 := fun r => by
    rw [pointAndAux_apply_of_ne_zero hlies _ (hcl r).1]
    exact (hcl r).1
  have hacc := hS.accepted_dataInteraction (hτ := hτ) (hρ := hρ) hcl
    (hS.connected_dataInteraction hpart hcl hΓ h1Γ)
  have h1 := fun b => labelCount_dataInteraction (n := n) (hit := hit)
    (clause := fun r : Slot s (countKind s d atom n k) w.blocks => C r.literal.symbol)
    (hτ := hτ) (hρ := hρ) b
  have hD := hS.isSlotData_dataInteraction (hτ := hτ) (hρ := hρ) hcl
  obtain ⟨b₀⟩ := Switching.nonempty_blocks w
  rw [← (hmain _ hacc ⟨b₀, by rw [h1]; exact one_ne_zero⟩).1, Configuration.plainCount_mk,
    Interaction.resolvent, countPlain_resolventWith hacc.admissible,
    hS.sum_countPlain_eq hacc h1 hD]
  exact sum_slot_symbol hF hd fun a => (C a).plainCount

/-- **Step (g), second part, at the record focus** (the theorem "Tight types at F_rec"
(LOG-154), being placed in Paper III (Logic) Section 5.6): when the clauses of `u` with literals
are wires of one atom that form a partition of the leaves, they have no plain terms, the residual
`K₀` of step (a) is empty, for all counts and switchings, and `lf(u) = 0`. Raising the count at
the leaf `j` with the sign `-` of a clause `E` from `0` to `1` adds the plain terms of `E` to
those of `K₀` (`plainCount_residual_countPoint`), while `K₀` stays the same, as the auxiliary
clauses do not depend on the counts and `rec` is injective. -/
theorem emptyResidual_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {atom : Sym → Atom}
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hcover : ∀ a ∈ F.leaves, ∃ E, u E ≠ 0 ∧ a ∈ E.leafSet)
    (hwire : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → IsWire s atom E) :
    (∀ E, u E ≠ 0 → E.leafSet.Nonempty → E.plainCount = 0) ∧
      (∀ (k : Sym → ℕ) (w : Switching F) (K₀ : Configuration Sym),
        (pointAndAux u (kindAux s (countKind s d atom n k)) w.blocks).execution ↑F.leaves =
          recordSeries m K₀ → K₀ = 1) ∧
      Series.literalFree u = 0 := by
  classical
  choose C₀ hC₀ using hcover
  let C : Sym → Configuration Sym := fun a => if h : a ∈ F.leaves then C₀ a h else 1
  have hC : ∀ a ∈ F.leaves, u (C a) ≠ 0 ∧ a ∈ (C a).leafSet := fun a ha => by
    have e : C a = C₀ a ha := dite_eq_left ha
    rw [e]
    exact hC₀ a ha
  have hκ := (countKind_facts (F := F) (atom := atom) s hd (fun _ => 0)).1
  have hpts := points_countKind (o := o) s hd (fun _ => 0) hu
  obtain ⟨K₀, hK₀, -, -, -, -, hexec, -⟩ :=
    recordsCount_blockTests hn s (Switching.leftmost F) hF hκ hpts
  have hexec' : ∀ k : Sym → ℕ,
      (pointAndAux u (kindAux s (countKind s d atom n k)) (Switching.leftmost F).blocks).execution
        ↑F.leaves = recordSeries m K₀ := fun k => by
    rw [kindAux_countKind s d atom n k fun _ => 0]
    exact hexec
  -- the plain terms of a clause with literals
  have hplain : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → E.plainCount = 0 := by
    intro E hE hne
    obtain ⟨j, hjE, hj, -⟩ := (hwire E hE hne).negative
    have hjF : j ∈ F.leaves := hsub E hE hjE
    have hC' : ∀ a ∈ F.leaves, u (Function.update C j E a) ≠ 0 ∧
        a ∈ (Function.update C j E a).leafSet := fun a ha => by
      by_cases haj : a = j
      · subst haj
        rw [Function.update_self]
        exact ⟨hE, hjE⟩
      · rw [Function.update_of_ne haj]
        exact hC a ha
    have h₀ := plainCount_residual_countPoint hn s hF hd hu hlies hone hsub hpart hwire
      (k := fun _ => 0) (fun _ => zero_le_one) (Switching.leftmost F) hC' (hexec' _)
    have h₁ := plainCount_residual_countPoint hn s hF hd hu hlies hone hsub hpart hwire
      (k := fun a => if a = j then 1 else 0) (fun a => by split_ifs <;> omega)
      (Switching.leftmost F) hC' (hexec' _)
    have hsplit : ∑ a ∈ F.leaves.filter (fun a => s a = .neg),
        ((if a = j then 1 else 0) + 1) * (Function.update C j E a).plainCount =
        ∑ a ∈ F.leaves.filter (fun a => s a = .neg),
          (0 + 1) * (Function.update C j E a).plainCount + E.plainCount := by
      simp only [add_mul, one_mul, zero_add, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_filter, hjF, hj, and_self, ite_true, Function.update_self]
      ring
    omega
  -- the residual is empty
  have hK : ∀ (k : Sym → ℕ) (w : Switching F) (K₀' : Configuration Sym),
      (pointAndAux u (kindAux s (countKind s d atom n k)) w.blocks).execution ↑F.leaves =
        recordSeries m K₀' → K₀' = 1 := by
    intro k w K₀' h
    rw [kindAux_countKind s d atom n k fun _ => 0] at h
    obtain ⟨K₁, hK₁, -, -, -, -, hexec₁, -⟩ := recordsCount_blockTests hn s w hF hκ hpts
    obtain rfl : K₀' = K₁ := recordSeries_injective m (h.symm.trans hexec₁)
    refine Configuration.eq_one_of_plainCount_eq_zero hK₁ ?_
    rw [plainCount_residual_countPoint hn s hF hd hu hlies hone hsub hpart hwire
      (k := fun _ => 0) (fun _ => zero_le_one) w hC h]
    exact Finset.sum_eq_zero fun a ha => by
      rw [hplain _ (hC a (Finset.mem_filter.1 ha).1).1 ⟨a, (hC a (Finset.mem_filter.1 ha).1).2⟩,
        mul_zero]
  refine ⟨hplain, hK, funext fun E => ?_⟩
  show (if E.Free Set.univ then u E else 0) = 0
  split_ifs with hfree
  · by_contra hE
    have hx : pointAndAux u (kindAux s (countKind s d atom n fun _ => 0))
        (Switching.leftmost F).blocks E ≠ 0 := by
      rw [pointAndAux_apply_of_ne_zero hlies _ hE]
      exact hE
    refine execution_ne_zero_of_free (R := ↑F.leaves) hx hfree ?_
    rw [hexec, hK _ _ _ hexec, recordSeries_one]
  · rfl

/-- **Step (g) at the record focus: `u = Σ_J w_J`** (the theorem "Tight types at F_rec"
(LOG-154)): when the clauses of `u` with literals are wires of one atom whose leaves weigh `1`
and form a partition of the leaves, `u` is the series of a linking of `F`. -/
theorem linkingSeries_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {atom : Sym → Atom}
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hsub : ∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves)
    (hpart : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hcover : ∀ a ∈ F.leaves, ∃ E, u E ≠ 0 ∧ a ∈ E.leafSet)
    (hwire : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → IsWire s atom E ∧ partWeight u E.leafSet = 1) :
    ∃ L : Finset (Sym × Sym), IsLinking atom s F.leaves L ∧ u = linkingSeries L := by
  classical
  obtain ⟨hplain, -, hlf⟩ := emptyResidual_countPoint hn s hF hd hu hlies hone hsub hpart hcover
    fun E hE hne => (hwire E hE hne).1
  have hne : ∀ E, u E ≠ 0 → E.leafSet.Nonempty := by
    intro E hE
    by_contra hemp
    have hfree : E.Free Set.univ := by
      rw [← Configuration.mk_out E, Configuration.free_mk]
      intro x hx hlit
      cases x with
      | term t => exact hlit
      | literal a => exact hemp ⟨a.symbol, Configuration.symbol_mem_leafSet hx⟩
    have e := congrFun hlf E
    rw [show Series.literalFree u E = if E.Free Set.univ then u E else 0 from rfl,
      ite_eq_left hfree] at e
    exact hE e
  exact exists_linking hsub hpart hcover hne fun E hE hne' =>
    ⟨(hwire E hE hne').1, hplain E hE hne', (hwire E hE hne').2⟩

end RecordFocus

/-! ## Uniform points -/

section Uniform

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {o : Sym}

/-- **Step (g) for uniform points: `u = Σ_J w_J`** (the theorem "Tight types at F_rec"
(LOG-154), being placed in Paper III (Logic) Section 5.6): for a uniform point `u` of `F` for a
class of interpretations that contains the free interpretation, `A_#^d` and `A_#^d` with the
spare clause, with marks `d` that tell the atoms of the leaves apart, `u` is the series of a
linking of `F`. -/
theorem linkingSeries_uniform {Cl : Set (Interpretation Atom Sym)} {atom : Sym → Atom} (y : ℕ)
    (hfree : shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}) ∈ Cl)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n)
    (hdinj : ∀ a ∈ F.leaves, ∀ b ∈ F.leaves, d (atom a) = d (atom b) → atom a = atom b)
    (hcount : shapeInterpretation m o (fun _ => .pos)
      (fun α => Set.range (markShape (d α) (.symbol n))) ∈ Cl)
    {b : Term Sym} (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α)
    (hspare : spareInterpretation m o (fun α => Set.range (markShape (d α) (.symbol n))) b ∈ Cl)
    (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) :
    ∃ L : Finset (Sym × Sym), IsLinking atom s F.leaves L ∧ u = linkingSeries L := by
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := leafPartition_freePoint y hn s hF (hu.2 _ hfree)
  exact linkingSeries_countPoint hn s hF hd (hu.2 _ hcount) hu.1 hb₁ hb₂ hb₃ hb₄
    fun E hE hne =>
      have h := isWire_uniform y hfree hd hdinj hcount hb hspare hn s hF hu E hE hne
      ⟨h.1, h.2.2⟩

/-- **Step (g) for the tight interpretations: `u = Σ_J w_J`** (the theorem "Tight types at
F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6): a uniform point of `F` is the
series of a linking of `F`. -/
theorem linkingSeries_tight {atom : Sym → Atom} (hn : n ≠ m) (s : Sym → Sign)
    (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F) :
    ∃ L : Finset (Sym × Sym), IsLinking atom s F.leaves L ∧ u = linkingSeries L := by
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ :=
    leafPartition_freePoint 0 hn s hF (hu.2 _ (shapeInterpretation_mem m o _ _))
  exact linkingSeries_countPoint hn s hF (d := fun _ : Atom => numeral n 1)
    (fun _ => ⟨vars_numeral n 1, fun h => by cases h⟩)
    (hu.2 _ (shapeInterpretation_mem m o _ _)) hu.1 hb₁ hb₂ hb₃ hb₄ fun E hE hne =>
      have h := isWire_tight hn s hF hu E hE hne
      ⟨h.1, h.2.2⟩

end Uniform

end AtOne

end Contraction
