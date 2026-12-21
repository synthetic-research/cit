import TranscendentalSyntax.Execution.Roles
import TranscendentalSyntax.Interactions.LinkEnds
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.NegativeLeaves

/-!
# Slots of the main clauses: the classification of step (f)

Step (f) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6 (label `proofs:thm:rec-tight`), puts the shape `q_n^{d_{m'}}` at the leaf
`α*`, `j`, of a set `J` of leaves, and the shape with one literal at the other leaves `α*`, and
reads: "By (a) and (e), an accepted interaction with a main clause has one instance of each main
clause, one instance of a clause with the set of leaves `J'`, linked to the main clauses at all
its leaves, for each `J' ≠ J`, and `n` instances of clauses with the set of leaves `J`, one at
each literal of `q_n^{d_{m'}}`; at each leaf `α` of `J` one of these `n` is linked to `μ^i`, and
the others to instances of `aux^i`." With the converse, it concludes that
`∏_{J' ≠ J} A_{J'} · T(n) = 1`. This module proves the half `1 ≤ ∏_{J' ≠ J} A_{J'} · T(n)`, in
the form `1 ≤ Σ_hit ∏_r W(hit⁻¹(r); e_r)`, whose right side is `∏_{J' ≠ J} A_{J'} · T(n)` when
the sets of leaves of the clauses with literals form the partition of step (b): each class of
accepted interactions with a main clause is fixed by its data, and weighs the product of the
weights of the clauses of its data. The converse, which builds an accepted interaction from data,
is not formalised here, nor are the regrouping and the case analysis that follow it in the
paper.

The statement holds for every choice of shapes at the leaves with the sign `-`, not only at `j`.
A *slot* is a position of the main clause of a block that holds a literal at a leaf with the sign
`-` (`Slot`). The paper's `n` instances at `j`, and its one instance for each `J' ≠ J`, are the
instances at the slots; its partition `S_1, …, S_n` is the map `hit` that sends each leaf with
the sign `+` to the slot whose instance is linked to the leaf part `μ^i` at that leaf.

* **The leaf parts of `A_#^d`** (`IsMarkKind`, `isMarkKind_countKind`, `auxClause`,
  `IsMarkKind.pointAndAux_cases`, `IsMarkKind.pointAndAux_auxClause`): at a leaf with the sign
  `+`, the leaf part `[a^-(mark a)]` and the auxiliary clause `[a^-(c_0)]`; at a leaf with the sign
  `-`, a shape with ground arguments. A clause of `u` with the auxiliary clauses is a clause of `u`
  or an auxiliary clause, of the weight `1`.
* **Ground arguments** (`GroundArgs`, `IsMarkKind.groundArgs_mainBlock`, `Slot.subst_arg`): the
  main clauses have ground arguments, so a solution sends the argument of every literal linked to
  a main clause or to an auxiliary clause to that ground argument (the core's
  `Interaction.subst_rename_eq_of_linked`).
* **Roles** (`IsMain`, `IsPoint`, `IsAux`, `SlotRole`, `HasRole`,
  `SlotHypotheses.roleAssignment`): in an accepted interaction with one instance of each main
  clause, under the hypotheses of step (f) (`SlotHypotheses`), every instance is an instance of a
  main clause, the instance at a slot, linked to the literal of the slot, or an auxiliary clause
  linked to the instance at a slot (`SlotHypotheses.literal_cases`); different instances have
  different roles.
* **Data** (`IsSlotData`, `SlotHypotheses.exists_isSlotData`, `SlotHypotheses.hit_iff`,
  `SlotHypotheses.exists_isAux_iff`): the clause at each slot and the map `hit` fix the roles that
  occur and the links between roles (`RolePartner`, `RoleLink`,
  `SlotHypotheses.roleLink_of_linked`, `SlotHypotheses.roleLink_functional`), so two accepted
  interactions with the same data are isomorphic (`SlotHypotheses.isomorphic_of_isSlotData`, by
  the core's `Interaction.isomorphic_of_roles`).
* **The equations of a slot** (`slotTarget`, `Matches`, `SlotClause`, `slotWeight`,
  `SlotHypotheses.matches_of_isSlotData`): the clause at a slot `r` has the leaf of `r` and the
  leaves sent to `r`, and one substitution sends its arguments to the argument of the literal of
  `r` at the leaf of `r`, to the marks at the leaves sent to `r`, and to `c_0` at its other leaves
  with the sign `+`. These are the equations of `W(S; e)` in the paper, with `S` the leaves sent to
  `r` and `e` the argument of the literal of `r`.
* **Weights** (`roleWeight`, `SlotHypotheses.interactionWeight_eq`,
  `SlotHypotheses.groupoidWeight_eq`): the main and auxiliary clauses have the weight `1`, and an
  accepted interaction with a main clause is a tree, whose only automorphism is the identity
  (`InstanceIso.autCard_eq_one_of_isTree`; the paper cites Lemma `lem:free-action` here), so the
  weight of its class is the product of the weights of the clauses at the slots.
* **The classification** (`SlotData`, `tsum_slotData_weight`,
  `SlotHypotheses.exists_injective_slotData`, `SlotHypotheses.one_le_tsum_slotWeight`,
  `one_le_tsum_slotWeight_countPoint`): the classes with a main clause embed into the data, with
  their weights, so the total weight `1` of these classes (step (a)) is at most the sum over the
  maps `hit` of the products of the slot weights. At the record focus this holds for every point
  `u` of the type of `F` in `A_#^d` with steps (b) and (e), any counts and any switching.

Core declarations used: `Interaction.isomorphic_of_roles`, `Interaction.RoleAssignment` (from
`Execution.Roles`, new); `Interaction.literals_of_linked`, `Interaction.subst_rename_eq_of_linked`,
`Term.subst_of_vars_eq_nil` (from `Interactions.LinkEnds`, new);
`Interaction.exists_linked_of_mem_endpoints`, `Interaction.Linked.eq_of_linked`,
`Interaction.inst_lt_of_literal_eq_some`, `Interaction.literal_eq_some`,
`Interaction.item_eq_some`, `Execution.rep_accepted`, `Execution.mk_out`, `Occurrence.eq_mk`,
`Sign.ne_iff_eq_flip`, `Sign.flip_ne`, `Sign.flip_flip`, `Term.rename`, `Term.subst_rename`.
Package declarations used: `countKind`, `countKind_of_pos`, `countKind_of_neg`, `countKind_facts`,
`points_countKind`, `heads_kindMain_subset`, `literalCount_mainBlock`, `pointAndAux_ne_zero`,
`Configuration.out_mk_ground` (from `NegativeLeaves`); `recordsCount_blockTests`, `pointAndAux`,
`mainClause`, `shapeInterpretation` (from `UniformRecords`); `CountIndex`, `countProgramme`,
`countLabel` (from `RecordsCount`); `labelCount`, `Series.single_apply_self`,
`Series.single_apply_of_ne` (from `LabelledClasses`); `countProgramme_clause`, `literalCount`,
`Configuration.literalCount_mk`, `Configuration.literalCount_eq_countAt_out`,
`Configuration.head_mem_heads`, `countAt`, `countAt_singleton`, `countAt_pos_of_getElem?`,
`eq_of_countAt_le_one`, `exists_getElem?_of_countAt_pos`, `eq_of_labelCount_le_one`,
`exists_index_of_labelCount_pos`, `Switching.exists_mem_blocks` (from `LeafLinks`);
`tsum_pi_prod`, `exists_literal_of_mem_leafSet`, `exists_literal_of_label_none` (from
`Choices`); `Configuration.ArgumentAt.prod`, `Configuration.argumentAt_mk`,
`Configuration.argumentAt_of_literalCount_eq_zero`, `literalCount_kindMain_of_ne` (from
`LeafArguments`); `LeafKind`, `kindMain`, `kindAux` (from `RecordedBlockTests`); `markShape`
(from `LeafFacts`); `Configuration.leafSet`, `eq_literal_of_rename` (from `LeafPartition`);
`signedOn`, `Configuration.heads_prod_subset` (from `InterfacePolars`); `leafGenerators` (from
`Interpretations`); `RecAccepts` (from `AtomTests`); `Formula.points` (from `BlockTests`);
`Switching.nonempty_blocks` (from `UniformChoices`); `Series.single_apply_ne_zero_iff` (from
`AtOne.Identity`); `Series.LiesOn`, `Programme.classWeight` (from `AtOne.Series`);
`interactionWeight`, `groupoidWeight` (from `Weights`); `InstanceIso.autCard_eq_one_of_isTree`
(from `Automorphisms`); `Configuration.mk_mul_mk`, `Configuration.one_def`, `Variant` (from
`ConfigurationAlgebra.Configuration`).
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

namespace AtOne

variable {Sym : Type u} [DecidableEq Sym]

/-! ## The auxiliary clauses -/

/-- **The auxiliary clause `[a^-(c_0)]`** at a leaf `a` with the sign `+`, with `c_0 = n`. -/
def auxClause (s : Sym → Sign) (n a : Sym) : Configuration Sym :=
  Configuration.mk [.literal ⟨(s a).flip, a, .symbol n⟩]

omit [DecidableEq Sym] in
theorem out_auxClause (s : Sym → Sign) (n a : Sym) :
    Configuration.out (auxClause s n a) = [.literal ⟨(s a).flip, a, .symbol n⟩] :=
  Configuration.out_mk_ground fun _ => rfl

omit [DecidableEq Sym] in
theorem auxClause_injective {s : Sym → Sign} {n a a' : Sym}
    (h : auxClause s n a = auxClause s n a') : a = a' := by
  have h₁ : ((s a).flip, a) ∈ (auxClause s n a').heads := by
    rw [← h]
    exact mem_heads_mk_literal.2 rfl
  exact (Prod.mk.inj (mem_heads_mk_literal.1 h₁)).2

omit [DecidableEq Sym] in
/-- A clause of a series on the leaves with the signs `s` is not an auxiliary clause. -/
theorem ne_auxClause {s : Sym → Sign} {R : Set Sym} {u : Series Sym}
    (hlies : u.LiesOn (signedOn s R)) {E : Configuration Sym} (hE : u E ≠ 0) (n a : Sym) :
    E ≠ auxClause s n a := by
  rintro rfl
  exact Sign.flip_ne _ (hlies _ hE (mem_heads_mk_literal.2 rfl)).2

/-! ## The leaf parts of `A_#^d` -/

/-- **The leaf parts of `A_#^d`**, for the marks `mark` (`mark a = d_m` at a leaf `a` of the atom
`α_m`), with `c_0 = n`: at a leaf with the sign `+`, the leaf part `[a^-(mark a)]` with the
auxiliary clause `[a^-(c_0)]`; at a leaf with the sign `-`, a shape with ground arguments. -/
structure IsMarkKind (s : Sym → Sign) (κ : Sym → LeafKind Sym) (mark : Sym → Term Sym) (n : Sym) :
    Prop where
  pos : ∀ a, s a = .pos → κ a = .count (mark a) (.symbol n)
  neg : ∀ a, s a = .neg → ∃ (t₀ t₁ : Term Sym) (k : ℕ), κ a = .polarCount t₀ t₁ k
  shapeGround : ∀ a t₀ t₁ k, κ a = .polarCount t₀ t₁ k →
    (∀ θ : ℕ → Term Sym, t₀.subst θ = t₀) ∧ ∀ θ : ℕ → Term Sym, t₁.subst θ = t₁

omit [DecidableEq Sym] in
theorem isMarkKind_countKind {Atom : Type v} (s : Sym → Sign) {d : Atom → Term Sym}
    (hd : ∀ α, (d α).vars = []) (atom : Sym → Atom) (n : Sym) (k : Sym → ℕ) :
    IsMarkKind s (countKind s d atom n k) (fun a => d (atom a)) n where
  pos _ hs := countKind_of_pos hs
  neg _ hs := ⟨_, _, _, countKind_of_neg hs⟩
  shapeGround a t₀ t₁ k' h := by
    unfold countKind at h
    split_ifs at h
    cases h
    exact ⟨Term.subst_of_vars_eq_nil (hd _), fun _ => rfl⟩

section Kinds

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {mark : Sym → Term Sym} {n : Sym}
  {u : Series Sym}

omit [DecidableEq Sym] in
theorem IsMarkKind.kindAux_of_neg (hκ : IsMarkKind s κ mark n) {a : Sym} (hs : s a = .neg) :
    kindAux s κ a = 0 := by
  obtain ⟨t₀, t₁, k, h⟩ := hκ.neg a hs
  unfold kindAux
  rw [h]

omit [DecidableEq Sym] in
theorem IsMarkKind.kindAux_of_pos (hκ : IsMarkKind s κ mark n) {a : Sym} (hs : s a = .pos) :
    kindAux s κ a = Series.single (auxClause s n a) 1 := by
  unfold kindAux
  rw [hκ.pos a hs]
  rfl

omit [DecidableEq Sym] in
theorem IsMarkKind.kindMain_of_pos (hκ : IsMarkKind s κ mark n) {a : Sym} (hs : s a = .pos) :
    kindMain s κ a = Configuration.mk [.literal ⟨(s a).flip, a, mark a⟩] := by
  unfold kindMain
  rw [hκ.pos a hs]

omit [DecidableEq Sym] in
/-- **A clause of `u` with the auxiliary clauses** is a clause of `u` or an auxiliary clause at a
leaf with the sign `+`. -/
theorem IsMarkKind.pointAndAux_cases (hκ : IsMarkKind s κ mark n) {B : Finset (Finset Sym)}
    {E : Configuration Sym} (h : pointAndAux u (kindAux s κ) B E ≠ 0) :
    u E ≠ 0 ∨ ∃ a, s a = .pos ∧ E = auxClause s n a := by
  rcases pointAndAux_ne_zero h with hu | ⟨a, t₀, t₁, ha, rfl⟩
  · exact Or.inl hu
  · by_cases hs : s a = .pos
    · rw [hκ.pos a hs, LeafKind.count.injEq] at ha
      obtain ⟨-, rfl⟩ := ha
      exact Or.inr ⟨a, hs, rfl⟩
    · obtain ⟨t₀', t₁', k, h⟩ := hκ.neg a (Sign.ne_iff_eq_flip.1 (Ne.symm hs))
      rw [h] at ha
      cases ha

omit [DecidableEq Sym] in
/-- **A clause of `u` keeps its weight** among the auxiliary clauses, for any leaf parts. -/
theorem pointAndAux_apply_of_ne_zero {R : Set Sym} (hlies : u.LiesOn (signedOn s R))
    (B : Finset (Finset Sym)) {E : Configuration Sym} (hE : u E ≠ 0) :
    pointAndAux u (kindAux s κ) B E = u E := by
  unfold pointAndAux
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero fun b _ => ?_, add_zero]
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold kindAux
  cases κ i with
  | count t₀ t₁ =>
    refine Series.single_apply_of_ne _ fun h => ?_
    subst h
    exact Sign.flip_ne _ (hlies _ hE (mem_heads_mk_literal.2 rfl)).2
  | single _ _ => rfl
  | polarSingle _ => rfl
  | polarCount _ _ _ => rfl

/-- **An auxiliary clause has the weight `1`**: it comes from its leaf alone, which lies in one
block. -/
theorem IsMarkKind.pointAndAux_auxClause (hκ : IsMarkKind s κ mark n) {F : Formula Sym}
    (hF : F.DistinctLeaves) (w : Switching F) (hlies : u.LiesOn (signedOn s ↑F.leaves)) {a : Sym}
    (ha : a ∈ F.leaves) (hs : s a = .pos) :
    pointAndAux u (kindAux s κ) w.blocks (auxClause s n a) = 1 := by
  unfold pointAndAux
  rw [Pi.add_apply, Finset.sum_apply]
  have hu : u (auxClause s n a) = 0 := by
    by_contra h
    exact ne_auxClause hlies h n a rfl
  have hterm : ∀ i, kindAux s κ i (auxClause s n a) = if i = a then 1 else 0 := by
    intro i
    by_cases hia : i = a
    · subst hia
      rw [hκ.kindAux_of_pos hs, Series.single_apply_self, ite_eq_left rfl]
    · rw [ite_eq_right hia]
      unfold kindAux
      cases κ i with
      | count t₀ t₁ =>
        refine Series.single_apply_of_ne _ fun h => hia ?_
        have h₁ : ((s a).flip, a) ∈
            (Configuration.mk [Item.literal ⟨(s i).flip, i, t₁⟩]).heads := by
          rw [← h]
          exact mem_heads_mk_literal.2 rfl
        exact ((Prod.mk.inj (mem_heads_mk_literal.1 h₁)).2).symm
      | single _ _ => rfl
      | polarSingle _ => rfl
      | polarCount _ _ _ => rfl
  have hblock : ∀ b ∈ w.blocks, (∑ i ∈ b, kindAux s κ i) (auxClause s n a) =
      if a ∈ b then 1 else 0 := by
    intro b _
    rw [Finset.sum_apply]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
  rw [hu, zero_add, Finset.sum_congr rfl hblock]
  obtain ⟨b₀, hb₀, hab₀⟩ := Switching.exists_mem_blocks w ha
  rw [Finset.sum_eq_single_of_mem b₀ hb₀ fun b hb hne => ?_, ite_eq_left hab₀]
  exact ite_eq_right fun hab =>
    Finset.disjoint_left.1 ((w.wellFormed hF).disjoint _ hb _ hb₀ hne) hab hab₀

/-! ## The main clauses -/

omit [DecidableEq Sym] in
/-- **The literals of the main clause of a block** are at its leaves, with the opposite signs. -/
theorem mainBlock_literal {b : Finset Sym} {q : ℕ} {x : Literal Sym}
    (hq : (Configuration.out (∏ i ∈ b, kindMain s κ i))[q]? = some (.literal x)) :
    x.symbol ∈ b ∧ x.sign = (s x.symbol).flip := by
  have h := Configuration.heads_prod_subset (H := signedOn (flipSigns s) ↑b) b _
    (fun i hi => (heads_kindMain_subset i).trans (by
      rw [Set.singleton_subset_iff]
      exact ⟨Finset.mem_coe.2 hi, rfl⟩))
    (Configuration.head_mem_heads (List.mem_of_getElem? hq))
  exact ⟨h.1, h.2⟩

/-- The main clause of a block has one literal at each of its leaves with the sign `+`. -/
theorem IsMarkKind.literalCount_mainBlock_eq_one (hκ : IsMarkKind s κ mark n) {b : Finset Sym}
    {a : Sym} (ha : a ∈ b) (hs : s a = .pos) : (∏ i ∈ b, kindMain s κ i).literalCount a = 1 := by
  rw [literalCount_mainBlock ha, hκ.kindMain_of_pos hs, Configuration.literalCount_mk,
    countAt_singleton, ite_eq_left rfl]

omit [DecidableEq Sym] in
/-- The main clause of a block has at a leaf with the sign `+` the mark of that leaf, when it is
ground. -/
theorem IsMarkKind.argumentAt_mainBlock (hκ : IsMarkKind s κ mark n) (b : Finset Sym) {a : Sym}
    (hs : s a = .pos) (hg : ∀ θ : ℕ → Term Sym, (mark a).subst θ = mark a) :
    (∏ i ∈ b, kindMain s κ i).ArgumentAt a (mark a) :=
  Configuration.ArgumentAt.prod hg b _ fun i _ => by
    classical
    by_cases hia : i = a
    · subst hia
      rw [hκ.kindMain_of_pos hs, Configuration.argumentAt_mk hg]
      intro y hy _
      rw [List.mem_singleton, Item.literal.injEq] at hy
      rw [hy]
    · exact Configuration.argumentAt_of_literalCount_eq_zero (literalCount_kindMain_of_ne hia)

omit [DecidableEq Sym] in
/-- An auxiliary clause of `u` with the auxiliary clauses comes from a leaf of a block, with the
sign `+`. -/
theorem IsMarkKind.mem_blocks_of_auxClause (hκ : IsMarkKind s κ mark n) {R : Set Sym}
    (hlies : u.LiesOn (signedOn s R)) {B : Finset (Finset Sym)} {a : Sym}
    (h : pointAndAux u (kindAux s κ) B (auxClause s n a) ≠ 0) :
    s a = .pos ∧ ∃ b ∈ B, a ∈ b := by
  have hu : u (auxClause s n a) = 0 := by
    by_contra h'
    exact ne_auxClause hlies h' n a rfl
  unfold pointAndAux at h
  rw [Pi.add_apply, hu, zero_add, Finset.sum_apply] at h
  obtain ⟨b, hb, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.sum_apply] at hb'
  obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb'
  unfold kindAux at hi'
  cases hκi : κ i with
  | count t₀ t₁ =>
    rw [hκi] at hi'
    have he := (Series.single_apply_ne_zero_iff one_ne_zero).1 hi'
    have h₁ : ((s a).flip, a) ∈ (Configuration.mk [Item.literal ⟨(s i).flip, i, t₁⟩]).heads := by
      rw [← he]
      exact mem_heads_mk_literal.2 rfl
    have hia : a = i := (Prod.mk.inj (mem_heads_mk_literal.1 h₁)).2
    subst hia
    refine ⟨?_, b, hb, hi⟩
    by_contra hs
    obtain ⟨t₀', t₁', k, h'⟩ := hκ.neg a (Sign.ne_iff_eq_flip.1 (Ne.symm hs))
    rw [h'] at hκi
    cases hκi
  | single _ _ => rw [hκi] at hi'; exact absurd rfl hi'
  | polarSingle _ => rw [hκi] at hi'; exact absurd rfl hi'
  | polarCount _ _ _ => rw [hκi] at hi'; exact absurd rfl hi'

end Kinds

/-! ## Ground arguments -/

/-- **Every literal of the list has an argument without variables**, fixed by substitutions. -/
def GroundArgs (L : Clause Sym) : Prop :=
  ∀ y : Literal Sym, Item.literal y ∈ L → ∀ θ : ℕ → Term Sym, y.arg.subst θ = y.arg

omit [DecidableEq Sym] in
theorem GroundArgs.map_rename {L : Clause Sym} (h : GroundArgs L) (f : ℕ → ℕ) :
    GroundArgs (L.map (Item.rename f)) := by
  intro y hy θ
  obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hy
  obtain ⟨z, rfl, rfl⟩ := eq_literal_of_rename hxy
  show (z.arg.rename f).subst θ = z.arg.rename f
  rw [Term.rename, h z hx, h z hx]

omit [DecidableEq Sym] in
theorem GroundArgs.of_variant {L L' : Clause Sym} (h : GroundArgs L)
    (hv : Variant L L') : GroundArgs L' := by
  obtain ⟨σ, hσ⟩ := hv
  exact fun y hy => h.map_rename σ y (hσ.symm.subset hy)

omit [DecidableEq Sym] in
theorem groundArgs_out_mk {L : Clause Sym} (h : GroundArgs L) :
    GroundArgs (Configuration.out (Configuration.mk L)) :=
  h.of_variant (Configuration.mk_eq_mk.1 (Configuration.mk_out (Configuration.mk L))).symm

omit [DecidableEq Sym] in
/-- **A product of configurations with ground arguments has ground arguments.** -/
theorem groundArgs_out_mul {C D : Configuration Sym} (hC : GroundArgs (Configuration.out C))
    (hD : GroundArgs (Configuration.out D)) : GroundArgs (Configuration.out (C * D)) := by
  rw [← Configuration.mk_out C, ← Configuration.mk_out D, Configuration.mk_mul_mk]
  refine groundArgs_out_mk ?_
  intro y hy θ
  rcases List.mem_append.1 hy with hy | hy
  · exact hC y hy θ
  · exact hD.map_rename _ y hy θ

omit [DecidableEq Sym] in
theorem groundArgs_out_prod {ι : Type*} (b : Finset ι) (f : ι → Configuration Sym)
    (h : ∀ i ∈ b, GroundArgs (Configuration.out (f i))) :
    GroundArgs (Configuration.out (∏ i ∈ b, f i)) := by
  classical
  induction b using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Configuration.one_def]
    exact groundArgs_out_mk fun _ hy => absurd hy List.not_mem_nil
  | insert j b hj ih =>
    rw [Finset.prod_insert hj]
    exact groundArgs_out_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section GroundMain

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {mark : Sym → Term Sym} {n : Sym}

omit [DecidableEq Sym] in
/-- **The main clauses have ground arguments**, when the marks are ground. -/
theorem IsMarkKind.groundArgs_mainBlock (hκ : IsMarkKind s κ mark n)
    (hg : ∀ a (θ : ℕ → Term Sym), (mark a).subst θ = mark a) (b : Finset Sym) :
    GroundArgs (Configuration.out (∏ i ∈ b, kindMain s κ i)) := by
  refine groundArgs_out_prod b _ fun i _ => ?_
  by_cases hs : s i = .pos
  · rw [hκ.kindMain_of_pos hs]
    refine groundArgs_out_mk fun y hy θ => ?_
    rw [List.mem_singleton, Item.literal.injEq] at hy
    rw [hy]
    exact hg i θ
  · obtain ⟨t₀, t₁, k, h⟩ := hκ.neg i (Sign.ne_iff_eq_flip.1 (Ne.symm hs))
    obtain ⟨h₀, h₁⟩ := hκ.shapeGround i t₀ t₁ k h
    unfold kindMain
    rw [h]
    refine groundArgs_out_mk fun y hy θ => ?_
    obtain ⟨t, ht, hty⟩ := List.mem_map.1 hy
    obtain rfl := Item.literal.inj hty
    rcases List.mem_cons.1 ht with rfl | ht'
    · exact h₀ θ
    · rw [List.eq_of_mem_replicate ht']
      exact h₁ θ

end GroundMain

/-! ## Slots and the leaves with the sign `+` -/

section Slots

variable (s : Sym → Sign) (κ : Sym → LeafKind Sym)

/-- **A slot**: a position `q` of the main clause `∏_{i ∈ b} μ^i` of a block `b` that holds a
literal at a leaf with the sign `-`, a literal of a shape. -/
def IsSlot (b : Finset Sym) (q : ℕ) : Prop :=
  ∃ x : Literal Sym, (Configuration.out (∏ i ∈ b, kindMain s κ i))[q]? = some (.literal x) ∧
    s x.symbol = .neg

/-- The slots of the blocks `B`. -/
abbrev Slot (B : Finset (Finset Sym)) : Type u := {r : B × ℕ // IsSlot s κ r.1.1 r.2}

/-- The leaves of `L` with the sign `+`. -/
abbrev PosLeaf (L : Finset Sym) : Type u := {a : Sym // a ∈ L ∧ s a = .pos}

variable {s κ} {B : Finset (Finset Sym)} {L : Finset Sym}

/-- The literal of a slot. -/
noncomputable def Slot.literal (r : Slot s κ B) : Literal Sym := r.2.choose

omit [DecidableEq Sym] in
theorem Slot.getElem?_literal (r : Slot s κ B) :
    (Configuration.out (∏ i ∈ r.1.1.1, kindMain s κ i))[r.1.2]? = some (.literal r.literal) :=
  r.2.choose_spec.1

omit [DecidableEq Sym] in
theorem Slot.sign_literal (r : Slot s κ B) : s r.literal.symbol = .neg :=
  r.2.choose_spec.2

omit [DecidableEq Sym] in
theorem Slot.literal_eq (r : Slot s κ B) {x : Literal Sym}
    (hx : (Configuration.out (∏ i ∈ r.1.1.1, kindMain s κ i))[r.1.2]? = some (.literal x)) :
    x = r.literal := by
  rw [Slot.getElem?_literal, Option.some.injEq, Item.literal.injEq] at hx
  exact hx.symm

omit [DecidableEq Sym] in
instance (B : Finset (Finset Sym)) : Finite (Slot s κ B) := by
  classical
  let N := B.sup fun b => (Configuration.out (∏ i ∈ b, kindMain s κ i)).length
  refine Finite.of_injective (β := B × Fin (N + 1)) (fun r => (r.1.1, ⟨r.1.2, ?_⟩)) ?_
  · have h₁ := (List.getElem?_eq_some_iff.1 r.2.choose_spec.1).1
    have h₂ : (Configuration.out (∏ i ∈ r.1.1.1, kindMain s κ i)).length ≤ N :=
      Finset.le_sup (f := fun b => (Configuration.out (∏ i ∈ b, kindMain s κ i)).length) r.1.1.2
    omega
  · intro r r' h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)

omit [DecidableEq Sym] in
instance (L : Finset Sym) : Finite (PosLeaf s L) :=
  Finite.of_injective (fun a : PosLeaf s L => (⟨a.1, a.2.1⟩ : L)) fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : L → Sym) h)

noncomputable instance (B : Finset (Finset Sym)) : Fintype (Slot s κ B) := Fintype.ofFinite _

omit [DecidableEq Sym] in
/-- **The literal of a slot has a ground argument**, when the marks are ground. -/
theorem Slot.subst_arg {mark : Sym → Term Sym} {n : Sym} (hκ : IsMarkKind s κ mark n)
    (hg : ∀ a (θ : ℕ → Term Sym), (mark a).subst θ = mark a) (r : Slot s κ B)
    (θ : ℕ → Term Sym) : r.literal.arg.subst θ = r.literal.arg :=
  hκ.groundArgs_mainBlock hg r.1.1.1 _ (List.mem_of_getElem? r.getElem?_literal) θ

/-- **The arguments that a slot asks of the clause at it**, when `hit` sends each leaf with the
sign `+` to a slot: at the leaf of the slot, the argument of its literal; at a leaf `a` with the
sign `+`, the mark of `a` when `hit` sends `a` to the slot, and `c_0 = n` otherwise. -/
noncomputable def slotTarget (mark : Sym → Term Sym) (n : Sym) (hit : PosLeaf s L → Slot s κ B)
    (r : Slot s κ B) (a : Sym) : Term Sym := by
  classical
  exact if a = r.literal.symbol then r.literal.arg
    else if h : a ∈ L ∧ s a = .pos then (if hit ⟨a, h⟩ = r then mark a else .symbol n)
    else .symbol n

theorem slotTarget_of_eq {mark : Sym → Term Sym} {n : Sym} {hit : PosLeaf s L → Slot s κ B}
    {r : Slot s κ B} {a : Sym} (h : a = r.literal.symbol) :
    slotTarget mark n hit r a = r.literal.arg := by
  unfold slotTarget
  rw [ite_eq_left h]

theorem slotTarget_of_hit {mark : Sym → Term Sym} {n : Sym} {hit : PosLeaf s L → Slot s κ B}
    {r : Slot s κ B} {a : Sym} (h : a ∈ L ∧ s a = .pos) (hh : hit ⟨a, h⟩ = r) :
    slotTarget mark n hit r a = mark a := by
  have hne : ¬ a = r.literal.symbol := fun he => by
    have := r.sign_literal
    rw [← he, h.2] at this
    cases this
  unfold slotTarget
  rw [ite_eq_right hne, dite_eq_left h, ite_eq_left hh]

theorem slotTarget_of_ne {mark : Sym → Term Sym} {n : Sym} {hit : PosLeaf s L → Slot s κ B}
    {r : Slot s κ B} {a : Sym} (h : a ∈ L ∧ s a = .pos) (hh : hit ⟨a, h⟩ ≠ r) :
    slotTarget mark n hit r a = .symbol n := by
  have hne : ¬ a = r.literal.symbol := fun he => by
    have := r.sign_literal
    rw [← he, h.2] at this
    cases this
  unfold slotTarget
  rw [ite_eq_right hne, dite_eq_left h, ite_eq_right hh]

/-- **The arguments of `E` unify, all together, with `g` at their leaves.** -/
def Matches (E : Configuration Sym) (g : Sym → Term Sym) : Prop :=
  ∃ σ : ℕ → Term Sym, ∀ x : Literal Sym, Item.literal x ∈ Configuration.out E →
    x.arg.subst σ = g x.symbol

/-- **A clause for a slot**, when `hit` sends each leaf with the sign `+` to a slot: a clause of
`u` with the leaf of the slot and the leaves that `hit` sends to it, whose arguments unify, all
together, with the targets of the slot. -/
def SlotClause (u : Series Sym) (mark : Sym → Term Sym) (n : Sym) (hit : PosLeaf s L → Slot s κ B)
    (r : Slot s κ B) (E : Configuration Sym) : Prop :=
  u E ≠ 0 ∧ r.literal.symbol ∈ E.leafSet ∧ (∀ a, hit a = r → a.1 ∈ E.leafSet) ∧
    Matches E (slotTarget mark n hit r)

/-- **The weight of a slot**: the total weight of the clauses for the slot (`W(S; e)` of the
paper, with `S` the leaves that `hit` sends to the slot and `e` the argument of the literal of the
slot). -/
noncomputable def slotWeight (u : Series Sym) (mark : Sym → Term Sym) (n : Sym)
    (hit : PosLeaf s L → Slot s κ B) (r : Slot s κ B) : ℝ≥0∞ :=
  ∑' E : {E : Configuration Sym // SlotClause u mark n hit r E}, u E

end Slots

/-! ## The hypotheses of step (f) -/

/-- **The hypotheses of step (f)** on a point `u` of `F`, with the leaf parts `κ` of `A_#^d` for
the marks `mark`: the marks have no variables; `F` has distinct leaves; `u` lies on the leaves of
`F` with the signs `s`; a clause of `u` has one literal at each of its leaves (step (b)), and
exactly one leaf with the sign `-` when it has literals (step (e)); and `ρ` and `τ` are `u` with
the auxiliary clauses and the main clauses of the blocks of `w`. -/
structure SlotHypotheses (s : Sym → Sign) (κ : Sym → LeafKind Sym) (mark : Sym → Term Sym)
    (n : Sym) (u : Series Sym) {F : Formula Sym} (w : Switching F) (ρ : Series Sym)
    (τ : w.blocks → Series Sym) : Prop where
  kind : IsMarkKind s κ mark n
  ground : ∀ a (θ : ℕ → Term Sym), (mark a).subst θ = mark a
  distinct : F.DistinctLeaves
  liesOn : u.LiesOn (signedOn s ↑F.leaves)
  one : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1
  negative : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∃ a ∈ E.leafSet, s a = .neg ∧
    ∀ b ∈ E.leafSet, s b = .neg → b = a
  series : ρ = pointAndAux u (kindAux s κ) w.blocks
  tests : ∀ b, τ b = Series.single (∏ i ∈ b.1, kindMain s κ i) 1

section Literals

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {mark : Sym → Term Sym} {n : Sym}
  {u : Series Sym} {F : Formula Sym} {w : Switching F} {ρ : Series Sym}
  {τ : w.blocks → Series Sym}

/-- **The three kinds of instances**: a literal of an instance is a literal of the main clause of
a block, with the sign opposite to that of its leaf; or a literal of a clause of `u`, with the
sign of its leaf; or the literal `a^-(c_0)` of an auxiliary clause, at the position `0`. -/
theorem SlotHypotheses.literal_cases (hS : SlotHypotheses s κ mark n u w ρ τ)
    {δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)} {o : Occurrence} {x : Literal Sym}
    (hx : δ.literal (countProgramme ρ τ).clause o = some x) :
    (∃ b i, δ.instances[o.inst]? = some i ∧ countLabel ρ τ i = some b ∧
      x.sign = (s x.symbol).flip ∧ x.symbol ∈ b.1 ∧
      (Configuration.out (∏ i ∈ b.1, kindMain s κ i))[o.pos]? = some (.literal x)) ∨
    (∃ E hE, δ.instances[o.inst]? = some (Sum.inl ⟨E, hE⟩) ∧ u E ≠ 0 ∧ x.sign = s x.symbol ∧
      (Configuration.out E)[o.pos]? = some (.literal x)) ∨
    (∃ hE, δ.instances[o.inst]? = some (Sum.inl ⟨auxClause s n x.symbol, hE⟩) ∧
      s x.symbol = .pos ∧ x = ⟨.neg, x.symbol, .symbol n⟩ ∧ o.pos = 0) := by
  obtain ⟨i, hi, hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rw [countProgramme_clause] at hq
  rcases i with ⟨E, hE⟩ | ⟨b, E, hE⟩
  · have hE' := hE
    rw [hS.series] at hE'
    rcases hS.kind.pointAndAux_cases hE' with hu | ⟨a, hs, rfl⟩
    · exact Or.inr (Or.inl ⟨E, hE, hi, hu,
        (hS.liesOn _ hu (Configuration.head_mem_heads (List.mem_of_getElem? hq))).2, hq⟩)
    · refine Or.inr (Or.inr ?_)
      change (Configuration.out (auxClause s n a))[o.pos]? = _ at hq
      rw [out_auxClause] at hq
      rcases Nat.eq_zero_or_pos o.pos with h0 | h0
      · rw [h0, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hq
        subst hq
        refine ⟨hE, hi, hs, ?_, h0⟩
        show Literal.mk (s a).flip a (.symbol n) = ⟨.neg, a, .symbol n⟩
        rw [hs]
        rfl
      · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at hq
        cases hq
  · left
    have hEb : E = ∏ i ∈ b.1, kindMain s κ i := by
      have h' := hE
      rw [hS.tests] at h'
      exact (Series.single_apply_ne_zero_iff one_ne_zero).1 h'
    subst hEb
    obtain ⟨h₁, h₂⟩ := mainBlock_literal hq
    exact ⟨b, _, hi, rfl, h₂, h₁, hq⟩

end Literals

/-! ## Roles of the instances -/

section Roles

variable {J : Type u} {ρ : Series Sym} {τ : J → Series Sym}

/-- **An instance of the main clause of `b`.** -/
def IsMain (δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)) (m : ℕ) (b : J) : Prop :=
  ∃ i, δ.instances[m]? = some i ∧ countLabel ρ τ i = some b

/-- **The instance at the position `q` of the main clause of `b`**: the instance linked to the
literal there. -/
def IsPoint (δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)) (m : ℕ) (b : J) (q : ℕ) :
    Prop :=
  ∃ m' q', IsMain δ m' b ∧ δ.Linked ⟨m', q⟩ ⟨m, q'⟩

/-- **An auxiliary instance at the position `q` of the main clause of `b`**: an instance of the
auxiliary clause at `a` linked to the instance at that position. -/
def IsAux (s : Sym → Sign) (n : Sym) (δ : TranscendentalSyntax.Interaction (CountIndex ρ τ))
    (m : ℕ) (b : J) (q : ℕ) (a : Sym) : Prop :=
  (∃ hE, δ.instances[m]? = some (Sum.inl ⟨auxClause s n a, hE⟩)) ∧
    ∃ m' q', IsPoint δ m' b q ∧ δ.Linked ⟨m, 0⟩ ⟨m', q'⟩

end Roles

/-- **The roles of the instances**: the main clause of a block, the clause at a slot, and the
auxiliary clause at a leaf linked to the clause at a slot. -/
inductive SlotRole (J S Sym : Type u) : Type u
  | main (b : J)
  | point (r : S)
  | aux (r : S) (a : Sym)

section RoleFacts

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {mark : Sym → Term Sym} {n : Sym}
  {u : Series Sym} {F : Formula Sym} {w : Switching F} {ρ : Series Sym}
  {τ : w.blocks → Series Sym} {δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}

variable (s κ n) in
/-- **The role of an instance.** -/
def HasRole (δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)) :
    ℕ → SlotRole w.blocks (Slot s κ w.blocks) Sym → Prop
  | m, .main b => IsMain δ m b
  | m, .point r => IsPoint δ m r.1.1 r.1.2
  | m, .aux r a => IsAux s n δ m r.1.1 r.1.2 a

theorem IsMain.inst_eq (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) {m m' : ℕ} {b : w.blocks}
    (h : IsMain δ m b) (h' : IsMain δ m' b) : m = m' := by
  obtain ⟨i, hi, hl⟩ := h
  obtain ⟨i', hi', hl'⟩ := h'
  exact eq_of_labelCount_le_one (h1 b).le hi hl hi' hl'

theorem IsMain.block_eq {m : ℕ} {b b' : w.blocks} (h : IsMain δ m b) (h' : IsMain δ m b') :
    b = b' := by
  obtain ⟨i, hi, hl⟩ := h
  obtain ⟨i', hi', hl'⟩ := h'
  rw [hi, Option.some.injEq] at hi'
  subst hi'
  rw [hl, Option.some.injEq] at hl'
  exact hl'

theorem exists_isMain (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (b : w.blocks) :
    ∃ m, IsMain δ m b := by
  obtain ⟨m, i, hm, hl⟩ := exists_index_of_labelCount_pos (lab := countLabel ρ τ) (j := b)
    (δ := δ) (by rw [h1 b]; exact Nat.one_pos)
  exact ⟨m, i, hm, hl⟩

/-- The instance of the main clause of `b` holds that clause. -/
theorem SlotHypotheses.getElem?_of_isMain (hS : SlotHypotheses s κ mark n u w ρ τ) {m : ℕ}
    {b : w.blocks} (h : IsMain δ m b) :
    ∃ hE, δ.instances[m]? = some (Sum.inr ⟨b, ∏ i ∈ b.1, kindMain s κ i, hE⟩) := by
  obtain ⟨i, hi, hl⟩ := h
  rcases i with E | ⟨b', E, hE⟩
  · simp [countLabel] at hl
  · simp only [countLabel, Sum.elim_inr, Option.some.injEq] at hl
    subst hl
    have hE' := hE
    rw [hS.tests] at hE'
    obtain rfl := (Series.single_apply_ne_zero_iff one_ne_zero).1 hE'
    exact ⟨hE, hi⟩

/-- The literal at a position of the instance of the main clause of `b`. -/
theorem SlotHypotheses.literal_of_isMain (hS : SlotHypotheses s κ mark n u w ρ τ) {m : ℕ}
    {b : w.blocks} (h : IsMain δ m b) {q : ℕ} {x : Literal Sym}
    (hq : (Configuration.out (∏ i ∈ b.1, kindMain s κ i))[q]? = some (.literal x)) :
    δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some x := by
  obtain ⟨hE, hm⟩ := hS.getElem?_of_isMain h
  refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hm, ?_⟩)
  rw [countProgramme_clause]
  exact hq

/-- The literal at a position of an instance of a clause `E` of `ρ`. -/
theorem literal_of_inl {m : ℕ} {E : Configuration Sym} {hE : ρ E ≠ 0}
    (hm : δ.instances[m]? = some (Sum.inl ⟨E, hE⟩)) {q : ℕ} {x : Literal Sym}
    (hq : (Configuration.out E)[q]? = some (.literal x)) :
    δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some x :=
  Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hm, hq⟩)

/-- **The instance at a slot holds a clause of `u`**, whose literal linked to the literal of the
slot is at the leaf of the slot. -/
theorem SlotHypotheses.isPoint_cases (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    {m : ℕ} {r : Slot s κ w.blocks} (h : IsPoint δ m r.1.1 r.1.2) :
    ∃ (m₀ q : ℕ) (E : Configuration Sym) (hE : ρ E ≠ 0) (y : Literal Sym),
      IsMain δ m₀ r.1.1 ∧ δ.Linked ⟨m₀, r.1.2⟩ ⟨m, q⟩ ∧
      δ.instances[m]? = some (Sum.inl ⟨E, hE⟩) ∧ u E ≠ 0 ∧
      (Configuration.out E)[q]? = some (.literal y) ∧ y.symbol = r.literal.symbol := by
  obtain ⟨m₀, q, hm₀, hlk⟩ := h
  obtain ⟨x, y, hx, hy, -, hsym, hsign⟩ := Interaction.literals_of_linked hδ.admissible hlk
  rw [hS.literal_of_isMain hm₀ r.getElem?_literal, Option.some.injEq] at hx
  subst hx
  have hneg := r.sign_literal
  obtain ⟨-, hxs⟩ := mainBlock_literal r.getElem?_literal
  rcases hS.literal_cases hy with ⟨b, i, -, -, hys, -⟩ | ⟨E, hE, hm, hu, hys, hq⟩ |
      ⟨-, -, hpos, -⟩
  · exfalso
    have h₁ : y.sign = s r.literal.symbol := by rw [hsign, hxs, Sign.flip_flip]
    rw [hys, hsym] at h₁
    exact Sign.flip_ne _ h₁
  · exact ⟨m₀, q, E, hE, y, hm₀, hlk, hm, hu, hq, hsym⟩
  · exfalso
    rw [hsym, hneg] at hpos
    cases hpos

/-- The position of a literal of an instance of a clause `E` of `ρ` holds it in `E`. -/
theorem getElem?_of_literal_inl {m q : ℕ} {E : Configuration Sym} {hE : ρ E ≠ 0}
    (hm : δ.instances[m]? = some (Sum.inl ⟨E, hE⟩)) {x : Literal Sym}
    (hx : δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some x) :
    (Configuration.out E)[q]? = some (.literal x) := by
  obtain ⟨i, hi, hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rw [hm, Option.some.injEq] at hi
  subst hi
  exact hq

/-- Each slot has an instance at it. -/
theorem SlotHypotheses.exists_isPoint (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (r : Slot s κ w.blocks) :
    ∃ m, IsPoint δ m r.1.1 r.1.2 := by
  obtain ⟨m₀, hm₀⟩ := exists_isMain h1 r.1.1
  have hx := hS.literal_of_isMain hm₀ r.getElem?_literal
  obtain ⟨hmem, -⟩ := mainBlock_literal r.getElem?_literal
  have hleaf : r.literal.symbol ∈ (↑F.leaves : Set Sym) :=
    (w.wellFormed hS.distinct).subset _ r.1.1.2 hmem
  obtain ⟨o, ho⟩ := Interaction.exists_linked_of_mem_endpoints (hδ.complete _ _ hx hleaf)
  exact ⟨o.inst, m₀, o.pos, hm₀, ho⟩

/-- **Every instance of a clause of `u` is at a slot**: its literal at its leaf with the sign `-`
is linked to a literal of a shape. -/
theorem SlotHypotheses.exists_isPoint_of_inl (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) {m : ℕ} {E : Configuration Sym}
    {hE : ρ E ≠ 0} (hm : δ.instances[m]? = some (Sum.inl ⟨E, hE⟩)) (hu : u E ≠ 0) :
    ∃ r : Slot s κ w.blocks, IsPoint δ m r.1.1 r.1.2 := by
  have hmain : ∃ b, labelCount (countLabel ρ τ) b δ ≠ 0 := by
    obtain ⟨b⟩ := Switching.nonempty_blocks w
    exact ⟨b, by rw [h1 b]; exact one_ne_zero⟩
  obtain ⟨q, x, hx⟩ := exists_literal_of_label_none hδ hmain hm rfl
  have hxE : x.symbol ∈ E.leafSet := mem_leafSet_of_literal hx hm
  obtain ⟨j, hj, hsj, -⟩ := hS.negative E hu ⟨_, hxE⟩
  obtain ⟨q', y, hy, hyj⟩ := exists_literal_of_mem_leafSet hm hj
  have hyE := getElem?_of_literal_inl hm hy
  have hhead := hS.liesOn _ hu (Configuration.head_mem_heads (List.mem_of_getElem? hyE))
  obtain ⟨o, ho⟩ := Interaction.exists_linked_of_mem_endpoints (hδ.complete _ _ hy hhead.1)
  obtain ⟨y', z, hy', hz, -, hzs, hzsign⟩ := Interaction.literals_of_linked hδ.admissible ho
  rw [hy, Option.some.injEq] at hy'
  subst hy'
  rcases hS.literal_cases hz with ⟨b, i, hi, hl, -, -, hq⟩ | ⟨E', hE', -, -, hzsg, -⟩ |
      ⟨-, -, hpos, -⟩
  · have hslot : IsSlot s κ b.1 o.pos := ⟨z, hq, by rw [hzs, hyj]; exact hsj⟩
    exact ⟨⟨(b, o.pos), hslot⟩, o.inst, q', ⟨i, hi, hl⟩, ho.symm⟩
  · exfalso
    have hys : y.sign = s y.symbol := hhead.2
    rw [hzsign, hys, hzs] at hzsg
    exact Sign.flip_ne _ hzsg
  · exfalso
    rw [hzs, hyj, hsj] at hpos
    cases hpos

/-- **Every instance of an auxiliary clause is linked to the instance at a slot**: its literal is
linked to a literal with the sign `+`, which only the clauses of `u` have. -/
theorem SlotHypotheses.exists_isAux_of_inl (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) {m : ℕ} {a : Sym}
    {hE : ρ (auxClause s n a) ≠ 0} (hm : δ.instances[m]? = some (Sum.inl ⟨auxClause s n a, hE⟩)) :
    ∃ r : Slot s κ w.blocks, IsAux s n δ m r.1.1 r.1.2 a := by
  have hE' := hE
  rw [hS.series] at hE'
  obtain ⟨hs, b, hb, hab⟩ := hS.kind.mem_blocks_of_auxClause hS.liesOn hE'
  have hleaf : a ∈ (↑F.leaves : Set Sym) := (w.wellFormed hS.distinct).subset _ hb hab
  have hx : δ.literal (countProgramme ρ τ).clause ⟨m, 0⟩ = some ⟨(s a).flip, a, .symbol n⟩ :=
    literal_of_inl hm (by rw [out_auxClause]; rfl)
  obtain ⟨o, ho⟩ := Interaction.exists_linked_of_mem_endpoints (hδ.complete _ _ hx hleaf)
  obtain ⟨x', z, hx', hz, -, hzs, hzsign⟩ := Interaction.literals_of_linked hδ.admissible ho
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  rcases hS.literal_cases hz with ⟨-, -, -, -, hzsg, -⟩ | ⟨E, hE'', hi, hu, -, -⟩ |
      ⟨-, -, -, hzeq, -⟩
  · exfalso
    rw [hzsign, hzs, Sign.flip_flip] at hzsg
    exact Sign.flip_ne _ hzsg.symm
  · obtain ⟨r, hr⟩ := hS.exists_isPoint_of_inl hδ h1 hi hu
    exact ⟨r, ⟨hE, hm⟩, o.inst, o.pos, hr, ho⟩
  · exfalso
    have hzn : z.sign = .neg := by rw [hzeq]
    rw [hzsign, Sign.flip_flip, hs] at hzn
    cases hzn

/-- The instance at a slot is not an instance of a main clause. -/
theorem SlotHypotheses.not_isMain_of_isPoint (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    {m : ℕ} {r : Slot s κ w.blocks} (h : IsPoint δ m r.1.1 r.1.2) {b : w.blocks} :
    ¬ IsMain δ m b := by
  rintro ⟨i, hi, hl⟩
  obtain ⟨-, -, E, hE, -, -, -, hm, -⟩ := hS.isPoint_cases hδ h
  rw [hm, Option.some.injEq] at hi
  subst hi
  simp [countLabel] at hl

/-- **One slot for each instance at a slot**: the literals of the instance linked to literals of
shapes are at its one leaf with the sign `-`, where it has one literal. -/
theorem SlotHypotheses.isPoint_slot_eq (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    {m : ℕ} {r r' : Slot s κ w.blocks} (h : IsPoint δ m r.1.1 r.1.2)
    (h' : IsPoint δ m r'.1.1 r'.1.2) : r = r' := by
  obtain ⟨m₀, q, E, hE, y, hm₀, hlk, hm, hu, hq, hy⟩ := hS.isPoint_cases hδ h
  obtain ⟨m₀', q', E', hE', y', hm₀', hlk', hm', -, hq', hy'⟩ := hS.isPoint_cases hδ h'
  rw [hm, Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hm'
  subst hm'
  have hj : y.symbol ∈ E.leafSet := by
    show 0 < E.literalCount y.symbol
    rw [Configuration.literalCount_eq_countAt_out]
    exact countAt_pos_of_getElem? hq rfl
  have hj' : y'.symbol ∈ E.leafSet := by
    show 0 < E.literalCount y'.symbol
    rw [Configuration.literalCount_eq_countAt_out]
    exact countAt_pos_of_getElem? hq' rfl
  obtain ⟨j, -, -, hjuniq⟩ := hS.negative E hu ⟨_, hj⟩
  have hyy : y'.symbol = y.symbol := by
    rw [hjuniq _ hj (by rw [hy]; exact r.sign_literal),
      hjuniq _ hj' (by rw [hy']; exact r'.sign_literal)]
  have hqq : q' = q := eq_of_countAt_le_one
    (by rw [← Configuration.literalCount_eq_countAt_out, hS.one E hu _ hj]) hq' hyy hq rfl
  subst hqq
  have he := Interaction.Linked.eq_of_linked hδ.admissible.disjoint hlk.symm hlk'.symm
  simp only [Occurrence.mk.injEq] at he
  obtain ⟨rfl, hpos⟩ := he
  have hb := hm₀.block_eq hm₀'
  exact Subtype.ext (Prod.ext hb hpos)

/-- **One instance at each slot.** -/
theorem IsPoint.inst_eq (hδ : δ.Accepted (countProgramme ρ τ).clause
      (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) {m m' : ℕ} {b : w.blocks} {q : ℕ}
    (h : IsPoint δ m b q) (h' : IsPoint δ m' b q) : m = m' := by
  obtain ⟨m₀, q₀, hm₀, hlk⟩ := h
  obtain ⟨m₀', q₀', hm₀', hlk'⟩ := h'
  obtain rfl := hm₀.inst_eq h1 hm₀'
  have he := Interaction.Linked.eq_of_linked hδ.admissible.disjoint hlk hlk'
  simp only [Occurrence.mk.injEq] at he
  exact he.1

/-- An auxiliary instance has one leaf and one slot. -/
theorem SlotHypotheses.isAux_eq (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    {m : ℕ} {r r' : Slot s κ w.blocks} {a a' : Sym} (h : IsAux s n δ m r.1.1 r.1.2 a)
    (h' : IsAux s n δ m r'.1.1 r'.1.2 a') : r = r' ∧ a = a' := by
  obtain ⟨⟨hE, hm⟩, m₁, q₁, hp, hlk⟩ := h
  obtain ⟨⟨hE', hm'⟩, m₂, q₂, hp', hlk'⟩ := h'
  rw [hm, Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hm'
  refine ⟨?_, auxClause_injective hm'⟩
  have he := Interaction.Linked.eq_of_linked hδ.admissible.disjoint hlk hlk'
  simp only [Occurrence.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  exact hS.isPoint_slot_eq hδ hp hp'

/-- **One auxiliary instance at each leaf of the instance at a slot.** -/
theorem SlotHypotheses.isAux_inst_eq (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) {m m' : ℕ} {r : Slot s κ w.blocks}
    {a : Sym} (h : IsAux s n δ m r.1.1 r.1.2 a) (h' : IsAux s n δ m' r.1.1 r.1.2 a) :
    m = m' := by
  obtain ⟨⟨hE, hm⟩, m₁, q₁, hp, hlk⟩ := h
  obtain ⟨⟨hE', hm'⟩, m₂, q₂, hp', hlk'⟩ := h'
  obtain rfl := hp.inst_eq hδ h1 hp'
  obtain ⟨-, -, E, hE₁, -, -, -, hm₁, hu, -⟩ := hS.isPoint_cases hδ hp
  -- the two literals of the instance at the slot are at `a`
  have hlit : ∀ (k q : ℕ) (hk : ρ (auxClause s n a) ≠ 0),
      δ.instances[k]? = some (Sum.inl ⟨auxClause s n a, hk⟩) →
      δ.Linked ⟨k, 0⟩ ⟨m₁, q⟩ → ∃ y : Literal Sym,
        (Configuration.out E)[q]? = some (.literal y) ∧ y.symbol = a := by
    intro k q hk hk' hl
    obtain ⟨x, y, hx, hy, -, hys, -⟩ := Interaction.literals_of_linked hδ.admissible hl
    rw [literal_of_inl hk' (by rw [out_auxClause]; rfl), Option.some.injEq] at hx
    subst hx
    exact ⟨y, getElem?_of_literal_inl hm₁ hy, hys⟩
  obtain ⟨y₁, hy₁, hy₁a⟩ := hlit m q₁ hE hm hlk
  obtain ⟨y₂, hy₂, hy₂a⟩ := hlit m' q₂ hE' hm' hlk'
  have haE : a ∈ E.leafSet := by
    show 0 < E.literalCount a
    rw [Configuration.literalCount_eq_countAt_out]
    exact countAt_pos_of_getElem? hy₁ hy₁a
  have hqq : q₁ = q₂ := eq_of_countAt_le_one
    (by rw [← Configuration.literalCount_eq_countAt_out, hS.one E hu _ haE]) hy₁ hy₁a hy₂ hy₂a
  subst hqq
  have he := Interaction.Linked.eq_of_linked hδ.admissible.disjoint hlk.symm hlk'.symm
  simp only [Occurrence.mk.injEq] at he
  exact he.1

/-- The instance at a slot is not an auxiliary instance. -/
theorem SlotHypotheses.not_isAux_of_isPoint (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    {m : ℕ} {r r' : Slot s κ w.blocks} {a : Sym} (h : IsPoint δ m r.1.1 r.1.2) :
    ¬ IsAux s n δ m r'.1.1 r'.1.2 a := by
  rintro ⟨⟨hE, hm⟩, -⟩
  obtain ⟨-, -, E, hE', -, -, -, hm', hu, -⟩ := hS.isPoint_cases hδ h
  rw [hm, Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hm'
  exact ne_auxClause hS.liesOn hu n a hm'.symm

/-- An auxiliary instance is not an instance of a main clause. -/
theorem not_isMain_of_isAux {m : ℕ} {b b' : w.blocks} {q : ℕ} {a : Sym}
    (h : IsAux s n δ m b q a) : ¬ IsMain δ m b' := by
  rintro ⟨i, hi, hl⟩
  obtain ⟨⟨hE, hm⟩, -⟩ := h
  rw [hm, Option.some.injEq] at hi
  subst hi
  simp [countLabel] at hl

/-- **The roles of the instances of an accepted interaction with one instance of each main
clause**: each instance has exactly one role, and different instances have different roles. -/
theorem SlotHypotheses.roleAssignment (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) :
    Interaction.RoleAssignment δ (HasRole s κ n δ) where
  lt m x h := by
    cases x with
    | main b =>
      obtain ⟨i, hi, -⟩ := h
      exact (List.getElem?_eq_some_iff.1 hi).1
    | point r =>
      obtain ⟨m', q', -, hlk⟩ := h
      exact hδ.admissible.inst_lt_of_mem_endpoints hlk.right_mem_endpoints
    | aux r a =>
      obtain ⟨⟨_, hm⟩, -⟩ := h
      exact (List.getElem?_eq_some_iff.1 hm).1
  exists_role m hm := by
    obtain ⟨i, hi⟩ : ∃ i, δ.instances[m]? = some i := ⟨_, List.getElem?_eq_getElem hm⟩
    rcases i with ⟨E, hE⟩ | ⟨b, E, hE⟩
    · have hE' := hE
      rw [hS.series] at hE'
      rcases hS.kind.pointAndAux_cases hE' with hu | ⟨a, -, rfl⟩
      · obtain ⟨r, hr⟩ := hS.exists_isPoint_of_inl hδ h1 hi hu
        exact ⟨.point r, hr⟩
      · obtain ⟨r, hr⟩ := hS.exists_isAux_of_inl hδ h1 hi
        exact ⟨.aux r a, hr⟩
    · exact ⟨.main b, _, hi, rfl⟩
  unique m x x' h h' := by
    cases x with
    | main b =>
      cases x' with
      | main b' => exact congrArg _ (IsMain.block_eq h h')
      | point r' => exact absurd h (hS.not_isMain_of_isPoint hδ h')
      | aux r' a' => exact absurd h (not_isMain_of_isAux h')
    | point r =>
      cases x' with
      | main b' => exact absurd h' (hS.not_isMain_of_isPoint hδ h)
      | point r' => exact congrArg _ (hS.isPoint_slot_eq hδ h h')
      | aux r' a' => exact absurd h' (hS.not_isAux_of_isPoint hδ h)
    | aux r a =>
      cases x' with
      | main b' => exact absurd h' (not_isMain_of_isAux h)
      | point r' => exact absurd h (hS.not_isAux_of_isPoint hδ h')
      | aux r' a' =>
        obtain ⟨hr, ha⟩ := hS.isAux_eq hδ h h'
        rw [hr, ha]
  injective m m' x h h' := by
    cases x with
    | main b => exact IsMain.inst_eq h1 h h'
    | point r => exact IsPoint.inst_eq hδ h1 h h'
    | aux r a => exact hS.isAux_inst_eq hδ h1 h h'

/-- The position of a literal of the instance of the main clause of `b` holds it in that
clause. -/
theorem SlotHypotheses.getElem?_of_literal_isMain (hS : SlotHypotheses s κ mark n u w ρ τ)
    {m q : ℕ} {b : w.blocks} (hm : IsMain δ m b) {x : Literal Sym}
    (hx : δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some x) :
    (Configuration.out (∏ i ∈ b.1, kindMain s κ i))[q]? = some (.literal x) := by
  obtain ⟨hE, hm'⟩ := hS.getElem?_of_isMain hm
  obtain ⟨i, hi, hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rw [hm', Option.some.injEq] at hi
  subst hi
  exact hq

/-- **One literal of the main clauses at each leaf with the sign `+`**: two occurrences of
literals at such a leaf in instances of main clauses are one. -/
theorem SlotHypotheses.main_eq_of_pos (hS : SlotHypotheses s κ mark n u w ρ τ)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) {m m' q q' : ℕ} {b b' : w.blocks}
    (hm : IsMain δ m b) (hm' : IsMain δ m' b') {x x' : Literal Sym}
    (hx : δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some x)
    (hx' : δ.literal (countProgramme ρ τ).clause ⟨m', q'⟩ = some x')
    (hxx : x'.symbol = x.symbol) (hs : s x.symbol = .pos) :
    (⟨m, q⟩ : Occurrence) = ⟨m', q'⟩ := by
  have hq := hS.getElem?_of_literal_isMain hm hx
  have hq' := hS.getElem?_of_literal_isMain hm' hx'
  obtain ⟨hxb, -⟩ := mainBlock_literal hq
  obtain ⟨hxb', -⟩ := mainBlock_literal hq'
  have hbb : b = b' := by
    by_contra hne
    exact Finset.disjoint_left.1 ((w.wellFormed hS.distinct).disjoint _ b.2 _ b'.2
      fun h => hne (Subtype.ext h)) hxb (hxx ▸ hxb')
  subst hbb
  obtain rfl := hm.inst_eq h1 hm'
  have hqq := eq_of_countAt_le_one (by rw [← Configuration.literalCount_eq_countAt_out,
    hS.kind.literalCount_mainBlock_eq_one hxb hs]) hq rfl hq' hxx
  rw [hqq]

end RoleFacts

/-! ## The data of an interaction -/


section Data

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {mark : Sym → Term Sym} {n : Sym}
  {u : Series Sym} {F : Formula Sym} {w : Switching F} {ρ : Series Sym}
  {τ : w.blocks → Series Sym} {δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
  {hit : PosLeaf s F.leaves → Slot s κ w.blocks} {clause : Slot s κ w.blocks → Configuration Sym}

variable (s κ n) in
/-- **The clause of a role**, for the clauses `clause` at the slots. -/
def roleClause (clause : Slot s κ w.blocks → Configuration Sym) :
    SlotRole w.blocks (Slot s κ w.blocks) Sym → Configuration Sym
  | .main b => ∏ i ∈ b.1, kindMain s κ i
  | .point r => clause r
  | .aux _ a => auxClause s n a

/-- **The data of an interaction**: the clause `clause r` at each slot `r`, and, for each leaf
`a` with the sign `+`, the slot `hit a` whose instance is linked to the main clause at `a`. -/
structure IsSlotData (δ : TranscendentalSyntax.Interaction (CountIndex ρ τ))
    (hit : PosLeaf s F.leaves → Slot s κ w.blocks)
    (clause : Slot s κ w.blocks → Configuration Sym) : Prop where
  clause_spec : ∀ r, ∃ m hE, IsPoint δ m r.1.1 r.1.2 ∧
    δ.instances[m]? = some (Sum.inl ⟨clause r, hE⟩)
  hit_spec : ∀ a : PosLeaf s F.leaves, ∃ (m q m' q' : ℕ) (x : Literal Sym) (b : w.blocks),
    IsPoint δ m (hit a).1.1 (hit a).1.2 ∧ IsMain δ m' b ∧
    δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some x ∧ x.symbol = a.1 ∧
    δ.Linked ⟨m, q⟩ ⟨m', q'⟩

/-- The instance at a slot holds the clause of the data there. -/
theorem IsSlotData.getElem?_of_isPoint (hD : IsSlotData δ hit clause)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) {m : ℕ} {r : Slot s κ w.blocks}
    (hm : IsPoint δ m r.1.1 r.1.2) : ∃ hE, δ.instances[m]? = some (Sum.inl ⟨clause r, hE⟩) := by
  obtain ⟨m', hE, hm', hi⟩ := hD.clause_spec r
  obtain rfl := IsPoint.inst_eq hδ h1 hm hm'
  exact ⟨hE, hi⟩

/-- **The slot of a leaf with the sign `+`**: the literal at that leaf of the instance at a slot
is linked to the main clause exactly when the data send the leaf to that slot. -/
theorem SlotHypotheses.hit_iff (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause) {m q : ℕ}
    {r : Slot s κ w.blocks} (hm : IsPoint δ m r.1.1 r.1.2) {x : Literal Sym}
    (hx : δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some x)
    (ha : x.symbol ∈ F.leaves ∧ s x.symbol = .pos) :
    hit ⟨x.symbol, ha⟩ = r ↔ ∃ m' q' b, IsMain δ m' b ∧ δ.Linked ⟨m, q⟩ ⟨m', q'⟩ := by
  obtain ⟨m₁, q₁, m₁', q₁', x₁, b₁, hp₁, hmain₁, hx₁, hx₁a, hlk₁⟩ := hD.hit_spec ⟨x.symbol, ha⟩
  constructor
  · intro hhit
    rw [hhit] at hp₁
    obtain rfl := IsPoint.inst_eq hδ h1 hp₁ hm
    obtain ⟨-, -, E, hE, -, -, -, hmE, hu, -⟩ := hS.isPoint_cases hδ hm
    have hq₁ := getElem?_of_literal_inl hmE hx₁
    have hq := getElem?_of_literal_inl hmE hx
    have hmemE : x.symbol ∈ E.leafSet := by
      show 0 < E.literalCount x.symbol
      rw [Configuration.literalCount_eq_countAt_out]
      exact countAt_pos_of_getElem? hq rfl
    have hqq : q₁ = q := eq_of_countAt_le_one
      (by rw [← Configuration.literalCount_eq_countAt_out, hS.one E hu _ hmemE]) hq₁ hx₁a hq rfl
    subst hqq
    exact ⟨m₁', q₁', b₁, hmain₁, hlk₁⟩
  · rintro ⟨m', q', b, hmain, hlk⟩
    obtain ⟨x', y, hx', hy, -, hys, -⟩ := Interaction.literals_of_linked hδ.admissible hlk
    rw [hx, Option.some.injEq] at hx'
    subst hx'
    obtain ⟨x₁', y₁, hx₁', hy₁, -, hy₁s, -⟩ := Interaction.literals_of_linked hδ.admissible hlk₁
    rw [hx₁, Option.some.injEq] at hx₁'
    subst hx₁'
    have heq := hS.main_eq_of_pos h1 hmain hmain₁ hy hy₁ (by rw [hy₁s, hys, hx₁a])
      (by rw [hys]; exact ha.2)
    rw [← heq] at hlk₁
    have he := Interaction.Linked.eq_of_linked hδ.admissible.disjoint hlk.symm hlk₁.symm
    simp only [Occurrence.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact (hS.isPoint_slot_eq hδ hp₁ hm)

/-- **The literals of an instance with a role are those of the clause of its role.** -/
theorem SlotHypotheses.getElem?_roleClause (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause) {m q : ℕ}
    {x : SlotRole w.blocks (Slot s κ w.blocks) Sym} (hm : HasRole s κ n δ m x) {y : Literal Sym}
    (hy : δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some y) :
    (Configuration.out (roleClause s κ n clause x))[q]? = some (.literal y) := by
  cases x with
  | main b => exact hS.getElem?_of_literal_isMain hm hy
  | point r =>
    obtain ⟨hE, hi⟩ := hD.getElem?_of_isPoint hδ h1 hm
    exact getElem?_of_literal_inl hi hy
  | aux r a =>
    obtain ⟨⟨hE, hi⟩, -⟩ := hm
    exact getElem?_of_literal_inl hi hy

omit [DecidableEq Sym] in
theorem pos_eq_zero_of_auxClause {a : Sym} {q : ℕ} {it : Item Sym}
    (h : (Configuration.out (auxClause s n a))[q]? = some it) : q = 0 := by
  rw [out_auxClause] at h
  have := (List.getElem?_eq_some_iff.1 h).1
  simp only [List.length_singleton] at this
  omega

variable (s κ) in
/-- **The role and position at the other end of a link**, from the role and position `q` of one
end, whose literal is at the leaf `a`: from a literal of a shape, the instance at its slot; from
the literal of the main clause at a leaf `a` with the sign `+`, the instance at the slot `hit a`;
from the literal of the instance at a slot at its leaf with the sign `-`, the literal of the slot;
from its literal at a leaf `a` with the sign `+`, the main clause when `hit a` is the slot, and the
auxiliary instance at `a` otherwise; from an auxiliary instance, the instance at its slot. -/
def RolePartner (hit : PosLeaf s F.leaves → Slot s κ w.blocks) :
    SlotRole w.blocks (Slot s κ w.blocks) Sym → ℕ → SlotRole w.blocks (Slot s κ w.blocks) Sym →
      ℕ → Sym → Prop
  | .main b, q, y, _, a => (s a = .neg ∧ ∃ h, y = .point ⟨(b, q), h⟩) ∨
      ∃ h, y = .point (hit ⟨a, h⟩)
  | .point r, _, y, q', a => (s a = .neg ∧ y = .main r.1.1 ∧ q' = r.1.2) ∨
      (∃ h, hit ⟨a, h⟩ = r ∧ ∃ b, y = .main b ∧ a ∈ b.1) ∨
      ((∀ h, hit ⟨a, h⟩ ≠ r) ∧ s a = .pos ∧ y = .aux r a)
  | .aux r _, _, y, _, _ => y = .point r

variable (s κ n) in
/-- **The links between roles**: the two positions hold literals at one leaf, and the second
role and position are those that `RolePartner` gives. -/
def RoleLink (hit : PosLeaf s F.leaves → Slot s κ w.blocks)
    (clause : Slot s κ w.blocks → Configuration Sym)
    (p p' : SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ) : Prop :=
  ∃ x x' : Literal Sym,
    (Configuration.out (roleClause s κ n clause p.1))[p.2]? = some (.literal x) ∧
    (Configuration.out (roleClause s κ n clause p'.1))[p'.2]? = some (.literal x') ∧
    x'.symbol = x.symbol ∧ RolePartner s κ hit p.1 p.2 p'.1 p'.2 x.symbol

/-- **The other end of a link is the one that `RolePartner` gives.** -/
theorem SlotHypotheses.rolePartner_of_linked (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause)
    {o o' : Occurrence} (hlk : δ.Linked o o') {x x' : SlotRole w.blocks (Slot s κ w.blocks) Sym}
    (hx : HasRole s κ n δ o.inst x) (hx' : HasRole s κ n δ o'.inst x') {y : Literal Sym}
    (hy : δ.literal (countProgramme ρ τ).clause o = some y) :
    RolePartner s κ hit x o.pos x' o'.pos y.symbol := by
  have hr := hS.roleAssignment hδ h1
  obtain ⟨y₁, y', hy₁, hy', hleaf, hsym, hsign⟩ := Interaction.literals_of_linked hδ.admissible hlk
  rw [hy, Option.some.injEq] at hy₁
  subst hy₁
  have hleaf' : y.symbol ∈ F.leaves := Finset.mem_coe.1 hleaf
  cases x with
  | main b =>
    have hq := hS.getElem?_of_literal_isMain hx hy
    obtain ⟨-, hysg⟩ := mainBlock_literal hq
    by_cases hs : s y.symbol = .neg
    · refine Or.inl ⟨hs, ⟨y, hq, hs⟩, ?_⟩
      have hp : HasRole s κ n δ o'.inst (.point ⟨(b, o.pos), ⟨y, hq, hs⟩⟩) :=
        ⟨o.inst, o'.pos, hx, hlk⟩
      exact hr.unique _ _ _ hx' hp
    · have hpos : s y.symbol = .pos := Sign.ne_iff_eq_flip.1 (Ne.symm hs)
      refine Or.inr ⟨⟨hleaf', hpos⟩, ?_⟩
      rcases hS.literal_cases hy' with ⟨-, -, -, -, hy'sg, -⟩ | ⟨E, hE, hi, hu, -, -⟩ |
          ⟨-, -, -, hy'eq, -⟩
      · exfalso
        rw [hsign, hysg, hsym, Sign.flip_flip] at hy'sg
        exact Sign.flip_ne _ hy'sg.symm
      · obtain ⟨r', hr'⟩ := hS.exists_isPoint_of_inl hδ h1 hi hu
        have hx'eq : x' = .point r' := hr.unique _ _ _ hx' hr'
        subst hx'eq
        have hh := (hS.hit_iff hδ h1 hD hr' hy' (by rw [hsym]; exact ⟨hleaf', hpos⟩)).2
          ⟨o.inst, o.pos, b, hx, hlk.symm⟩
        have he : (⟨y'.symbol, by rw [hsym]; exact ⟨hleaf', hpos⟩⟩ : PosLeaf s F.leaves) =
            ⟨y.symbol, hleaf', hpos⟩ := Subtype.ext hsym
        rw [← hh, he]
      · exfalso
        have hneg : y'.sign = .neg := by rw [hy'eq]
        rw [hsign, hysg, Sign.flip_flip, hpos] at hneg
        cases hneg
  | point r =>
    obtain ⟨m₀, q₀, E, hE₀, y₀, hm₀, hlk₀, hi₀, hu, hq₀, hy₀⟩ := hS.isPoint_cases hδ hx
    have hyE := getElem?_of_literal_inl hi₀ hy
    have hys : y.sign = s y.symbol :=
      (hS.liesOn _ hu (Configuration.head_mem_heads (List.mem_of_getElem? hyE))).2
    have hjE : y.symbol ∈ E.leafSet := by
      show 0 < E.literalCount y.symbol
      rw [Configuration.literalCount_eq_countAt_out]
      exact countAt_pos_of_getElem? hyE rfl
    by_cases hs : s y.symbol = .neg
    · have hj₀E : y₀.symbol ∈ E.leafSet := by
        show 0 < E.literalCount y₀.symbol
        rw [Configuration.literalCount_eq_countAt_out]
        exact countAt_pos_of_getElem? hq₀ rfl
      obtain ⟨j, -, -, hj⟩ := hS.negative E hu ⟨_, hjE⟩
      have hyy : y₀.symbol = y.symbol := by
        rw [hj _ hj₀E (by rw [hy₀]; exact r.sign_literal), hj _ hjE hs]
      have hqq : q₀ = o.pos := eq_of_countAt_le_one
        (by rw [← Configuration.literalCount_eq_countAt_out, hS.one E hu _ hjE]) hq₀ hyy hyE rfl
      have hlk₀' : δ.Linked o ⟨m₀, r.1.2⟩ := by
        rw [hqq] at hlk₀
        exact hlk₀.symm
      have he := Interaction.Linked.eq_of_linked hδ.admissible.disjoint hlk hlk₀'
      subst he
      exact Or.inl ⟨hs, hr.unique _ _ _ hx' hm₀, rfl⟩
    · have hpos : s y.symbol = .pos := Sign.ne_iff_eq_flip.1 (Ne.symm hs)
      by_cases hhit : ∃ h, hit ⟨y.symbol, h⟩ = r
      · obtain ⟨h, hh⟩ := hhit
        refine Or.inr (Or.inl ⟨h, hh, ?_⟩)
        obtain ⟨m', q', b', hmain', hlk'⟩ := (hS.hit_iff hδ h1 hD hx hy h).1 hh
        have he := Interaction.Linked.eq_of_linked hδ.admissible.disjoint hlk hlk'
        subst he
        refine ⟨b', hr.unique _ _ _ hx' hmain', ?_⟩
        have hq' := hS.getElem?_of_literal_isMain hmain' hy'
        rw [← hsym]
        exact (mainBlock_literal hq').1
      · push Not at hhit
        refine Or.inr (Or.inr ⟨hhit, hpos, ?_⟩)
        rcases hS.literal_cases hy' with ⟨b', i, hi', hl', -, -, -⟩ |
            ⟨E', hE', -, -, hy'sg, -⟩ | ⟨hE', hi', -, -, h0⟩
        · exfalso
          exact hhit ⟨hleaf', hpos⟩ ((hS.hit_iff hδ h1 hD hx hy ⟨hleaf', hpos⟩).2
            ⟨o'.inst, o'.pos, b', ⟨i, hi', hl'⟩, hlk⟩)
        · exfalso
          rw [hsign, hys, hsym] at hy'sg
          exact Sign.flip_ne _ hy'sg
        · have ho' : o' = ⟨o'.inst, 0⟩ := Occurrence.eq_mk rfl h0
          have hp : IsAux s n δ o'.inst r.1.1 r.1.2 y'.symbol :=
            ⟨⟨hE', hi'⟩, o.inst, o.pos, hx, by rw [← ho']; exact hlk.symm⟩
          have hx'eq : x' = .aux r y'.symbol := hr.unique _ _ _ hx' hp
          rw [hx'eq, hsym]
  | aux r a =>
    obtain ⟨⟨hE, hi⟩, m₁, q₁, hp₁, hlk₁⟩ := hx
    have h0 : o.pos = 0 := pos_eq_zero_of_auxClause (getElem?_of_literal_inl hi hy)
    have ho : o = ⟨o.inst, 0⟩ := Occurrence.eq_mk rfl h0
    have hlk' : δ.Linked ⟨o.inst, 0⟩ o' := by rw [← ho]; exact hlk
    have he := Interaction.Linked.eq_of_linked hδ.admissible.disjoint hlk' hlk₁
    subst he
    exact hr.unique _ _ _ hx' hp₁

/-- **The links of an interaction are links between roles.** -/
theorem SlotHypotheses.roleLink_of_linked (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause)
    {o o' : Occurrence} (hlk : δ.Linked o o') {x x' : SlotRole w.blocks (Slot s κ w.blocks) Sym}
    (hx : HasRole s κ n δ o.inst x) (hx' : HasRole s κ n δ o'.inst x') :
    RoleLink s κ n hit clause (x, o.pos) (x', o'.pos) := by
  obtain ⟨y, y', hy, hy', -, hsym, -⟩ := Interaction.literals_of_linked hδ.admissible hlk
  exact ⟨y, y', hS.getElem?_roleClause hδ h1 hD hx hy, hS.getElem?_roleClause hδ h1 hD hx' hy',
    hsym, hS.rolePartner_of_linked hδ h1 hD hlk hx hx' hy⟩

/-- **A role and a position have one partner**, when the clauses at the slots are clauses of
`u`. -/
theorem SlotHypotheses.roleLink_functional (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hclause : ∀ r, u (clause r) ≠ 0) (p p₁ p₂ : SlotRole w.blocks (Slot s κ w.blocks) Sym × ℕ)
    (h₁ : RoleLink s κ n hit clause p p₁) (h₂ : RoleLink s κ n hit clause p p₂) : p₁ = p₂ := by
  obtain ⟨x, x₁, hx, hx₁, hs₁, hp₁⟩ := h₁
  obtain ⟨x', x₂, hx', hx₂, hs₂, hp₂⟩ := h₂
  rw [hx, Option.some.injEq, Item.literal.injEq] at hx'
  subst hx'
  obtain ⟨y, q⟩ := p
  obtain ⟨y₁, q₁⟩ := p₁
  obtain ⟨y₂, q₂⟩ := p₂
  simp only at hx hx₁ hx₂ hp₁ hp₂ ⊢
  have hposeq : ∀ z : SlotRole w.blocks (Slot s κ w.blocks) Sym,
      (roleClause s κ n clause z).literalCount x.symbol ≤ 1 →
      (Configuration.out (roleClause s κ n clause z))[q₁]? = some (.literal x₁) →
      (Configuration.out (roleClause s κ n clause z))[q₂]? = some (.literal x₂) → q₁ = q₂ :=
    fun z hc ha hb => eq_of_countAt_le_one
      (by rw [← Configuration.literalCount_eq_countAt_out]; exact hc) ha hs₁ hb hs₂
  have hcount : ∀ r, (Configuration.out (clause r))[q₁]? = some (.literal x₁) →
      (clause r).literalCount x.symbol ≤ 1 := fun r h =>
    (hS.one _ (hclause r) _ (by
      show 0 < (clause r).literalCount x.symbol
      rw [Configuration.literalCount_eq_countAt_out]
      exact countAt_pos_of_getElem? h hs₁)).le
  cases y with
  | main b =>
    rcases hp₁ with ⟨hs, h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hp₂ with ⟨hs', h', he⟩ | ⟨h', he⟩
    · subst he
      rw [hposeq (.point ⟨(b, q), h⟩) (hcount _ hx₁) hx₁ hx₂]
    · exfalso
      rw [h'.2] at hs
      cases hs
    · exfalso
      rw [h.2] at hs'
      cases hs'
    · subst he
      rw [hposeq (.point (hit ⟨x.symbol, h⟩)) (hcount _ hx₁) hx₁ hx₂]
  | point r =>
    rcases hp₁ with ⟨hs, rfl, rfl⟩ | ⟨h, hh, b₁, rfl, hb₁⟩ | ⟨hh, hs, rfl⟩ <;>
      rcases hp₂ with ⟨hs', rfl, rfl⟩ | ⟨h', hh', b₂, rfl, hb₂⟩ | ⟨hh', hs', rfl⟩
    · rfl
    · exfalso
      rw [h'.2] at hs
      cases hs
    · exfalso
      rw [hs'] at hs
      cases hs
    · exfalso
      rw [h.2] at hs'
      cases hs'
    · have hbb : b₁ = b₂ := by
        by_contra hne
        exact Finset.disjoint_left.1 ((w.wellFormed hS.distinct).disjoint _ b₁.2 _ b₂.2
          fun h'' => hne (Subtype.ext h'')) hb₁ hb₂
      subst hbb
      rw [hposeq (.main b₁) (by
        show (∏ i ∈ b₁.1, kindMain s κ i).literalCount x.symbol ≤ 1
        rw [hS.kind.literalCount_mainBlock_eq_one hb₁ h.2]) hx₁ hx₂]
    · exact absurd hh (hh' h)
    · exfalso
      rw [hs'] at hs
      cases hs
    · exact absurd hh' (hh h')
    · rw [pos_eq_zero_of_auxClause hx₁, pos_eq_zero_of_auxClause hx₂]
  | aux r a =>
    subst hp₁
    subst hp₂
    rw [hposeq (.point r) (hcount _ hx₁) hx₁ hx₂]

/-- **The auxiliary instances of an interaction are fixed by its data**: there is an auxiliary
instance at the leaf `a` linked to the instance at the slot `r` exactly when the clause at `r`
has the leaf `a`, with the sign `+`, and the data do not send `a` to `r`. -/
theorem SlotHypotheses.exists_isAux_iff (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause)
    (r : Slot s κ w.blocks) (a : Sym) :
    (∃ m, IsAux s n δ m r.1.1 r.1.2 a) ↔
      a ∈ (clause r).leafSet ∧ s a = .pos ∧ ∀ h, hit ⟨a, h⟩ ≠ r := by
  constructor
  · rintro ⟨m, ⟨hE, hm⟩, m₁, q₁, hp₁, hlk₁⟩
    have hE' := hE
    rw [hS.series] at hE'
    obtain ⟨hs, -⟩ := hS.kind.mem_blocks_of_auxClause hS.liesOn hE'
    obtain ⟨hE₁, hi₁⟩ := hD.getElem?_of_isPoint hδ h1 hp₁
    have hx : δ.literal (countProgramme ρ τ).clause ⟨m, 0⟩ = some ⟨(s a).flip, a, .symbol n⟩ :=
      literal_of_inl hm (by rw [out_auxClause]; rfl)
    obtain ⟨x, y, hx', hy, -, hys, -⟩ := Interaction.literals_of_linked hδ.admissible hlk₁
    rw [hx, Option.some.injEq] at hx'
    subst hx'
    have hyq := getElem?_of_literal_inl hi₁ hy
    refine ⟨?_, hs, fun h hh => ?_⟩
    · show 0 < (clause r).literalCount a
      rw [Configuration.literalCount_eq_countAt_out]
      exact countAt_pos_of_getElem? hyq hys
    · have hya : y.symbol ∈ F.leaves ∧ s y.symbol = .pos := by
        rw [hys]
        exact h
      have hh' : hit ⟨y.symbol, hya⟩ = r := by
        have he : (⟨y.symbol, hya⟩ : PosLeaf s F.leaves) = ⟨a, h⟩ := Subtype.ext hys
        rw [he]
        exact hh
      obtain ⟨m', q', b, hmain, hlk'⟩ := (hS.hit_iff hδ h1 hD hp₁ hy hya).1 hh'
      have he := Interaction.Linked.eq_of_linked hδ.admissible.disjoint hlk₁.symm hlk'
      simp only [Occurrence.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact not_isMain_of_isAux ⟨⟨hE, hm⟩, m₁, q₁, hp₁, hlk₁⟩ hmain
  · rintro ⟨haE, hs, hh⟩
    obtain ⟨m₁, hp₁⟩ := hS.exists_isPoint hδ h1 r
    obtain ⟨hE₁, hi₁⟩ := hD.getElem?_of_isPoint hδ h1 hp₁
    obtain ⟨q, y, hy, hya⟩ := exists_literal_of_mem_leafSet hi₁ haE
    obtain ⟨-, -, E, hE, -, -, -, hiE, hu, -⟩ := hS.isPoint_cases hδ hp₁
    rw [hi₁, Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hiE
    have hyq := getElem?_of_literal_inl hi₁ hy
    have hhead := hS.liesOn _ (hiE ▸ hu) (Configuration.head_mem_heads (List.mem_of_getElem? hyq))
    obtain ⟨o, ho⟩ := Interaction.exists_linked_of_mem_endpoints (hδ.complete _ _ hy hhead.1)
    obtain ⟨y', z, hy', hz, -, hzs, hzsign⟩ := Interaction.literals_of_linked hδ.admissible ho
    rw [hy, Option.some.injEq] at hy'
    subst hy'
    subst hya
    rcases hS.literal_cases hz with ⟨b, i, hi, hl, -, -, -⟩ | ⟨E', hE', -, -, hzsg, -⟩ |
        ⟨hE', hi', -, -, h0⟩
    · exfalso
      have hya' : y.symbol ∈ F.leaves ∧ s y.symbol = .pos := ⟨hhead.1, hs⟩
      exact hh hya' ((hS.hit_iff hδ h1 hD hp₁ hy hya').2 ⟨o.inst, o.pos, b, ⟨i, hi, hl⟩, ho⟩)
    · exfalso
      have hys : y.sign = s y.symbol := hhead.2
      rw [hzsign, hys, hzs] at hzsg
      exact Sign.flip_ne _ hzsg
    · have ho' : o = ⟨o.inst, 0⟩ := Occurrence.eq_mk rfl h0
      have haux : IsAux s n δ o.inst r.1.1 r.1.2 z.symbol :=
        ⟨⟨hE', hi'⟩, m₁, q, hp₁, by rw [← ho']; exact ho.symm⟩
      exact ⟨o.inst, hzs ▸ haux⟩

/-- The clauses of the data are clauses of `u`. -/
theorem SlotHypotheses.u_clause_ne_zero (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (hD : IsSlotData δ hit clause) (r : Slot s κ w.blocks) : u (clause r) ≠ 0 := by
  obtain ⟨m, hE, hm, hi⟩ := hD.clause_spec r
  obtain ⟨-, -, E, hE', -, -, -, hiE, hu, -⟩ := hS.isPoint_cases hδ hm
  rw [hi, Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hiE
  rw [hiE]
  exact hu

open Classical in
variable (s κ n) in
/-- **The index of the instance of a role**: the main clause of `b`, the clause `clause r` of `u`
at the slot `r`, and the auxiliary clause at `a`. -/
noncomputable def roleIndex (clause : Slot s κ w.blocks → Configuration Sym) :
    SlotRole w.blocks (Slot s κ w.blocks) Sym → Option (CountIndex ρ τ)
  | .main b =>
    if h : τ b (∏ i ∈ b.1, kindMain s κ i) ≠ 0 then some (.inr ⟨b, _, h⟩) else none
  | .point r => if h : ρ (clause r) ≠ 0 then some (.inl ⟨clause r, h⟩) else none
  | .aux _ a => if h : ρ (auxClause s n a) ≠ 0 then some (.inl ⟨auxClause s n a, h⟩) else none

/-- **The index of an instance is that of its role.** -/
theorem SlotHypotheses.getElem?_eq_roleIndex (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause) (m : ℕ)
    (x : SlotRole w.blocks (Slot s κ w.blocks) Sym) (hm : HasRole s κ n δ m x) :
    δ.instances[m]? = roleIndex s κ n clause x := by
  cases x with
  | main b =>
    obtain ⟨hE, hi⟩ := hS.getElem?_of_isMain hm
    rw [hi, roleIndex, dite_eq_left hE]
  | point r =>
    obtain ⟨hE, hi⟩ := hD.getElem?_of_isPoint hδ h1 hm
    rw [hi, roleIndex, dite_eq_left hE]
  | aux r a =>
    obtain ⟨⟨hE, hi⟩, -⟩ := hm
    rw [hi, roleIndex, dite_eq_left hE]

/-- **Interactions with the same data are isomorphic**: the map that keeps roles. -/
theorem SlotHypotheses.isomorphic_of_isSlotData (hS : SlotHypotheses s κ mark n u w ρ τ)
    {δ' : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (hδ' : δ'.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1)
    (h1' : ∀ b, labelCount (countLabel ρ τ) b δ' = 1)
    (hD : IsSlotData δ hit clause) (hD' : IsSlotData δ' hit clause) : δ.Isomorphic δ' := by
  refine Interaction.isomorphic_of_roles hδ hδ' (hS.roleAssignment hδ h1)
    (hS.roleAssignment hδ' h1') (fun x => ?_) (roleIndex s κ n clause)
    (hS.getElem?_eq_roleIndex hδ h1 hD) (hS.getElem?_eq_roleIndex hδ' h1' hD')
    (RoleLink s κ n hit clause) (hS.roleLink_functional (hS.u_clause_ne_zero hδ hD))
    (fun l hl x₁ x₂ h₁ h₂ => ?_) (fun l hl x₁ x₂ h₁ h₂ => ?_)
  · cases x with
    | main b => exact ⟨fun _ => exists_isMain h1' b, fun _ => exists_isMain h1 b⟩
    | point r => exact ⟨fun _ => hS.exists_isPoint hδ' h1' r, fun _ => hS.exists_isPoint hδ h1 r⟩
    | aux r a =>
      exact (hS.exists_isAux_iff hδ h1 hD r a).trans (hS.exists_isAux_iff hδ' h1' hD' r a).symm
  · have hlk : δ.Linked l.1 l.2 := Or.inl hl
    exact ⟨hS.roleLink_of_linked hδ h1 hD hlk h₁ h₂,
      hS.roleLink_of_linked hδ h1 hD hlk.symm h₂ h₁⟩
  · have hlk : δ'.Linked l.1 l.2 := Or.inl hl
    exact ⟨hS.roleLink_of_linked hδ' h1' hD' hlk h₁ h₂,
      hS.roleLink_of_linked hδ' h1' hD' hlk.symm h₂ h₁⟩

/-- **Every accepted interaction with one instance of each main clause has data.** -/
theorem SlotHypotheses.exists_isSlotData (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) :
    ∃ (hit : PosLeaf s F.leaves → Slot s κ w.blocks)
      (clause : Slot s κ w.blocks → Configuration Sym), IsSlotData δ hit clause := by
  have hclause : ∀ r : Slot s κ w.blocks, ∃ (E : Configuration Sym) (m : ℕ) (hE : ρ E ≠ 0),
      IsPoint δ m r.1.1 r.1.2 ∧ δ.instances[m]? = some (Sum.inl ⟨E, hE⟩) := by
    intro r
    obtain ⟨m, hm⟩ := hS.exists_isPoint hδ h1 r
    obtain ⟨-, -, E, hE, -, -, -, hi, -⟩ := hS.isPoint_cases hδ hm
    exact ⟨E, m, hE, hm, hi⟩
  have hhit : ∀ a : PosLeaf s F.leaves, ∃ r : Slot s κ w.blocks, ∃ (m q m' q' : ℕ)
      (x : Literal Sym) (b : w.blocks), IsPoint δ m r.1.1 r.1.2 ∧ IsMain δ m' b ∧
      δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some x ∧ x.symbol = a.1 ∧
      δ.Linked ⟨m, q⟩ ⟨m', q'⟩ := by
    intro a
    obtain ⟨b, hb, hab⟩ := Switching.exists_mem_blocks w a.2.1
    obtain ⟨m', hm'⟩ := exists_isMain h1 ⟨b, hb⟩
    have hc : 0 < countAt a.1 (Configuration.out (∏ i ∈ b, kindMain s κ i)) := by
      rw [← Configuration.literalCount_eq_countAt_out,
        hS.kind.literalCount_mainBlock_eq_one hab a.2.2]
      exact Nat.one_pos
    obtain ⟨q', y, hq', hya⟩ := exists_getElem?_of_countAt_pos hc
    have hy := hS.literal_of_isMain hm' hq'
    obtain ⟨-, hysg⟩ := mainBlock_literal hq'
    have hreq : y.symbol ∈ (↑F.leaves : Set Sym) := by
      rw [hya]
      exact Finset.mem_coe.2 a.2.1
    obtain ⟨o, ho⟩ := Interaction.exists_linked_of_mem_endpoints (hδ.complete _ _ hy hreq)
    obtain ⟨y', z, hy', hz, -, hzs, hzsign⟩ := Interaction.literals_of_linked hδ.admissible ho
    rw [hy, Option.some.injEq] at hy'
    subst hy'
    rcases hS.literal_cases hz with ⟨-, -, -, -, hz2, -, -⟩ | ⟨E, hE, hi, hu, -, -⟩ |
        ⟨-, -, hzs', hzeq, -⟩
    · exfalso
      rw [hzsign, hysg, hzs, Sign.flip_flip] at hz2
      exact Sign.flip_ne _ hz2.symm
    · obtain ⟨r, hr⟩ := hS.exists_isPoint_of_inl hδ h1 hi hu
      exact ⟨r, o.inst, o.pos, m', q', z, ⟨b, hb⟩, hr, hm', hz, by rw [hzs, hya], ho.symm⟩
    · exfalso
      have hneg : z.sign = .neg := by rw [hzeq]
      rw [hzsign, hysg, Sign.flip_flip, ← hzs, hzs'] at hneg
      cases hneg
  choose clause m hE hcl using hclause
  choose hit hhit using hhit
  exact ⟨hit, clause, ⟨fun r => ⟨m r, hE r, hcl r⟩, hhit⟩⟩

/-- **The clause at each slot matches the targets of the slot** (`W(S; e)` of the paper): one
substitution sends the argument at the leaf of the slot to the argument of its literal, the
arguments at the leaves sent to the slot to their marks, and the others to `c_0 = n`. -/
theorem SlotHypotheses.matches_of_isSlotData (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause)
    (r : Slot s κ w.blocks) : Matches (clause r) (slotTarget mark n hit r) := by
  obtain ⟨σ, hσ⟩ := hδ.solvable
  obtain ⟨m, hE, hm, hi⟩ := hD.clause_spec r
  have hr := hS.roleAssignment hδ h1
  refine ⟨fun v => σ (slot m v), fun x hx => ?_⟩
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hx
  have hlit : δ.literal (countProgramme ρ τ).clause ⟨m, q⟩ = some x := literal_of_inl hi hq
  have hhead := hS.liesOn _ (hS.u_clause_ne_zero hδ hD r)
    (Configuration.head_mem_heads (List.mem_of_getElem? hq))
  obtain ⟨o', hlk⟩ := Interaction.exists_linked_of_mem_endpoints
    (hδ.complete _ _ hlit hhead.1)
  obtain ⟨x₁, z, hx₁, hz, -, hzs, -⟩ := Interaction.literals_of_linked hδ.admissible hlk
  rw [hlit, Option.some.injEq] at hx₁
  subst hx₁
  obtain ⟨x', hx'⟩ := hr.exists_role o'.inst (Interaction.inst_lt_of_literal_eq_some hz)
  have hpart := hS.rolePartner_of_linked hδ h1 hD hlk (x := .point r) hm hx' hlit
  have key : ∀ t : Term Sym, (∀ θ : ℕ → Term Sym, z.arg.subst θ = z.arg) → z.arg = t →
      x.arg.subst (fun v => σ (slot m v)) = t := fun t hg ht => by
    rw [← ht, ← Term.subst_rename]
    exact Interaction.subst_rename_eq_of_linked hσ hlk hlit hz hg
  rcases hpart with ⟨-, rfl, hpos⟩ | ⟨h, hh, b, rfl, -⟩ | ⟨hh, hs, rfl⟩
  · have hz' := hS.getElem?_of_literal_isMain hx' hz
    rw [hpos] at hz'
    have hzr := r.literal_eq hz'
    subst hzr
    rw [slotTarget_of_eq hzs.symm]
    exact key _ (r.subst_arg hS.kind hS.ground) rfl
  · rw [slotTarget_of_hit h hh]
    have hz' := hS.getElem?_of_literal_isMain hx' hz
    have harg := hS.kind.argumentAt_mainBlock b.1 h.2 (hS.ground _) z
      (List.mem_of_getElem? hz') hzs
    exact key _ (fun θ => by rw [harg]; exact hS.ground _ θ) harg
  · obtain ⟨⟨hE', hi'⟩, -⟩ := hx'
    have hz' := getElem?_of_literal_inl hi' hz
    rw [pos_eq_zero_of_auxClause hz', out_auxClause, List.getElem?_cons_zero, Option.some.injEq,
      Item.literal.injEq] at hz'
    subst hz'
    have hmem : x.symbol ∈ F.leaves ∧ s x.symbol = .pos := ⟨Finset.mem_coe.1 hhead.1, hs⟩
    rw [slotTarget_of_ne hmem (hh hmem)]
    exact key _ (fun _ => rfl) rfl

/-- The leaf of a slot is a leaf of the clause at it. -/
theorem SlotHypotheses.mem_leafSet_clause (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (hD : IsSlotData δ hit clause) (r : Slot s κ w.blocks) :
    r.literal.symbol ∈ (clause r).leafSet := by
  obtain ⟨m, hE, hm, hi⟩ := hD.clause_spec r
  obtain ⟨-, q, E, hE', y, -, -, hiE, -, hq, hy⟩ := hS.isPoint_cases hδ hm
  rw [hi, Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hiE
  subst hiE
  show 0 < (clause r).literalCount r.literal.symbol
  rw [Configuration.literalCount_eq_countAt_out]
  exact countAt_pos_of_getElem? hq hy

/-- The leaves that the data send to a slot are leaves of the clause at it. -/
theorem IsSlotData.mem_leafSet_of_hit (hD : IsSlotData δ hit clause)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) {a : PosLeaf s F.leaves}
    {r : Slot s κ w.blocks} (h : hit a = r) : a.1 ∈ (clause r).leafSet := by
  obtain ⟨m, q, -, -, x, -, hp, -, hx, hxa, -⟩ := hD.hit_spec a
  rw [h] at hp
  obtain ⟨hE, hi⟩ := hD.getElem?_of_isPoint hδ h1 hp
  show 0 < (clause r).literalCount a.1
  rw [Configuration.literalCount_eq_countAt_out]
  exact countAt_pos_of_getElem? (getElem?_of_literal_inl hi hx) hxa

/-! ## The weight of an interaction -/

variable (u) in
/-- **The weight of a role**: `u` of the clause at a slot, `1` for a main or auxiliary clause. -/
def roleWeight (clause : Slot s κ w.blocks → Configuration Sym) :
    SlotRole w.blocks (Slot s κ w.blocks) Sym → ℝ≥0∞
  | .main _ => 1
  | .point r => u (clause r)
  | .aux _ _ => 1

/-- **The weight of an instance is that of its role.** -/
theorem SlotHypotheses.weight_eq_roleWeight (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause) {m : ℕ}
    {i : CountIndex ρ τ} (hi : δ.instances[m]? = some i)
    {x : SlotRole w.blocks (Slot s κ w.blocks) Sym} (hm : HasRole s κ n δ m x) :
    (countProgramme ρ τ).weight i = roleWeight u clause x := by
  cases x with
  | main b =>
    obtain ⟨hE, hi'⟩ := hS.getElem?_of_isMain hm
    rw [hi', Option.some.injEq] at hi
    subst hi
    show τ b (∏ i ∈ b.1, kindMain s κ i) = 1
    rw [hS.tests b]
    exact Series.single_apply_self _ _
  | point r =>
    obtain ⟨hE, hi'⟩ := hD.getElem?_of_isPoint hδ h1 hm
    rw [hi', Option.some.injEq] at hi
    subst hi
    show ρ (clause r) = u (clause r)
    rw [hS.series]
    exact pointAndAux_apply_of_ne_zero hS.liesOn _ (hS.u_clause_ne_zero hδ hD r)
  | aux r a =>
    obtain ⟨⟨hE, hi'⟩, -⟩ := hm
    rw [hi', Option.some.injEq] at hi
    subst hi
    show ρ (auxClause s n a) = 1
    have hE' := hE
    rw [hS.series] at hE'
    obtain ⟨hs, b, hb, hab⟩ := hS.kind.mem_blocks_of_auxClause hS.liesOn hE'
    rw [hS.series]
    exact hS.kind.pointAndAux_auxClause hS.distinct w hS.liesOn
      ((w.wellFormed hS.distinct).subset b hb hab) hs

/-- **The weight of an interaction is the product of the weights of the clauses at the slots**:
the main and auxiliary clauses have the weight `1`, and there is one instance at each slot. -/
theorem SlotHypotheses.interactionWeight_eq (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (hD : IsSlotData δ hit clause) :
    interactionWeight (countProgramme ρ τ).weight δ = ∏ r, u (clause r) := by
  classical
  have hr := hS.roleAssignment hδ h1
  choose role hrole using fun i : Fin δ.instances.length => hr.exists_role i i.2
  have hw : ∀ i : Fin δ.instances.length,
      (countProgramme ρ τ).weight δ.instances[i.1] = roleWeight u clause (role i) := fun i =>
    hS.weight_eq_roleWeight hδ h1 hD (List.getElem?_eq_getElem i.2) (hrole i)
  choose pt hpt' using hS.exists_isPoint hδ h1
  have hpt : ∀ r, HasRole s κ n δ (pt r) (.point r) := hpt'
  have hlt : ∀ r, pt r < δ.instances.length := fun r => hr.lt _ _ (hpt r)
  have hsub : ∏ i, roleWeight u clause (role i) =
      ∏ i ∈ Finset.univ.filter (fun i => ∃ r, role i = .point r), roleWeight u clause (role i) := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
    cases h : role i with
    | main b => rfl
    | point r => exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, r, h⟩) hi
    | aux r a => rfl
  have hbij : ∏ r, u (clause r) =
      ∏ i ∈ Finset.univ.filter (fun i => ∃ r, role i = .point r), roleWeight u clause (role i) := by
    refine Finset.prod_bij (fun r _ => ⟨pt r, hlt r⟩) (fun r _ => ?_) (fun r₁ _ r₂ _ h => ?_)
      (fun i hi => ?_) (fun r _ => ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, r, hr.unique _ _ _ (hrole _) (hpt r)⟩
    · have h' : pt r₁ = pt r₂ := congrArg Fin.val h
      have h₂ := hpt r₂
      rw [← h'] at h₂
      exact SlotRole.point.inj (hr.unique _ _ _ (hpt r₁) h₂)
    · obtain ⟨-, r, hri⟩ := Finset.mem_filter.1 hi
      have hri' : HasRole s κ n δ i (.point r) := hri ▸ hrole i
      exact ⟨r, Finset.mem_univ _, Fin.ext (hr.injective _ _ _ (hpt r) hri')⟩
    · show u (clause r) = roleWeight u clause (role ⟨pt r, hlt r⟩)
      rw [hr.unique _ _ _ (hrole _) (hpt r)]
      rfl
  rw [interactionWeight, ← Fin.prod_univ_fun_getElem, Finset.prod_congr rfl fun i _ => hw i, hsub,
    ← hbij]

/-- **The groupoid weight of an accepted interaction with one instance of each main clause** is
the product of the weights of the clauses at the slots: a tree has only the identity as
automorphism. -/
theorem SlotHypotheses.groupoidWeight_eq (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed)
    (h1 : ∀ b, labelCount (countLabel ρ τ) b δ = 1) (ht : δ.IsTree)
    (hD : IsSlotData δ hit clause) :
    groupoidWeight (countProgramme ρ τ).weight δ = ∏ r, u (clause r) := by
  rw [groupoidWeight, InstanceIso.autCard_eq_one_of_isTree hδ.admissible ht, Nat.cast_one,
    div_one, hS.interactionWeight_eq hδ h1 hD]

end Data

/-! ## The classification -/

section Classification

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {mark : Sym → Term Sym} {n : Sym}
  {u : Series Sym} {F : Formula Sym} {w : Switching F} {ρ : Series Sym}
  {τ : w.blocks → Series Sym}

variable (s κ mark n u w) in
/-- **The valid data**: a map `hit` from the leaves with the sign `+` to the slots and, at each
slot `r`, a clause of `u` with the leaf of `r` whose arguments match the targets of `r`. -/
abbrev SlotData : Type u :=
  Σ hit : PosLeaf s F.leaves → Slot s κ w.blocks, ∀ r : Slot s κ w.blocks,
    {E : Configuration Sym // SlotClause u mark n hit r E}

/-- The weight of valid data: the product of the weights of its clauses. -/
noncomputable def SlotData.weight (x : SlotData s κ mark n u w) : ℝ≥0∞ := ∏ r, u (x.2 r).1

/-- **The total weight of the valid data** is the sum over the maps `hit` of the products of the
slot weights. -/
theorem tsum_slotData_weight :
    ∑' x : SlotData s κ mark n u w, x.weight =
      ∑' hit : PosLeaf s F.leaves → Slot s κ w.blocks, ∏ r, slotWeight u mark n hit r := by
  rw [tsum_sigma']
  refine tsum_congr fun hit => ?_
  have h := tsum_pi_prod (P := Slot s κ w.blocks)
    fun r (E : {E : Configuration Sym // SlotClause u mark n hit r E}) => u E.1
  exact h

/-- **The classes of accepted interactions with a main clause embed into the valid data, with
their weights**: each class has data, its weight is the product of the weights of the clauses
of its data, and classes with the same data are equal. -/
theorem SlotHypotheses.exists_injective_slotData (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hmain : ∀ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
      δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed →
      (∃ j, labelCount (countLabel ρ τ) j δ ≠ 0) →
      (∀ j, labelCount (countLabel ρ τ) j δ = 1) ∧ δ.IsTree) :
    ∃ Φ : {c : Execution (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed //
        ∃ j, labelCount (countLabel ρ τ) j
          (Execution.rep (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed c) ≠ 0} →
        SlotData s κ mark n u w, Function.Injective Φ ∧
      ∀ c, (countProgramme ρ τ).classWeight ↑F.leaves c.1 = (Φ c).weight := by
  have hex : ∀ c : {c : Execution (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed //
      ∃ j, labelCount (countLabel ρ τ) j
        (Execution.rep (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed c) ≠ 0},
      ∃ (hit : PosLeaf s F.leaves → Slot s κ w.blocks)
        (clause : Slot s κ w.blocks → Configuration Sym),
        IsSlotData (Execution.rep (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed
          c.1) hit clause := fun c =>
    hS.exists_isSlotData (Execution.rep_accepted _ _ _ c.1)
      (hmain _ (Execution.rep_accepted _ _ _ c.1) c.2).1
  choose hit clause hD using hex
  refine ⟨fun c => ⟨hit c, fun r => ⟨clause c r,
    hS.u_clause_ne_zero (Execution.rep_accepted _ _ _ c.1) (hD c) r,
    hS.mem_leafSet_clause (Execution.rep_accepted _ _ _ c.1) (hD c) r,
    fun a ha => (hD c).mem_leafSet_of_hit (Execution.rep_accepted _ _ _ c.1)
      (hmain _ (Execution.rep_accepted _ _ _ c.1) c.2).1 ha,
    hS.matches_of_isSlotData (Execution.rep_accepted _ _ _ c.1)
      (hmain _ (Execution.rep_accepted _ _ _ c.1) c.2).1 (hD c) r⟩⟩, fun c c' e => ?_,
    fun c => hS.groupoidWeight_eq (Execution.rep_accepted _ _ _ c.1)
      (hmain _ (Execution.rep_accepted _ _ _ c.1) c.2).1
      (hmain _ (Execution.rep_accepted _ _ _ c.1) c.2).2 (hD c)⟩
  have hh : hit c = hit c' := congrArg Sigma.fst e
  have hc : clause c = clause c' :=
    congrArg (fun x : SlotData s κ mark n u w => fun r => (x.2 r).1) e
  have hD' := hD c'
  rw [← hh, ← hc] at hD'
  have hiso := hS.isomorphic_of_isSlotData (Execution.rep_accepted _ _ _ c.1)
    (Execution.rep_accepted _ _ _ c'.1) (hmain _ (Execution.rep_accepted _ _ _ c.1) c.2).1
    (hmain _ (Execution.rep_accepted _ _ _ c'.1) c'.2).1 (hD c) hD'
  apply Subtype.ext
  rw [← Execution.mk_out _ _ _ c.1, ← Execution.mk_out _ _ _ c'.1]
  exact Quotient.sound hiso

/-- **Step (f) of the proof of the theorem "Tight types at F_rec"** (LOG-154), the
classification: when the accepted interactions with a main clause have one instance of each
main clause and are trees, with class weights adding up to `1` (step (a)), then
`1 ≤ Σ_hit ∏_r W(hit⁻¹(r); e_r)`, the sum over the maps `hit` from the leaves with the sign `+`
to the slots of the products of the slot weights. -/
theorem SlotHypotheses.one_le_tsum_slotWeight (hS : SlotHypotheses s κ mark n u w ρ τ)
    (hmain : ∀ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
      δ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed →
      (∃ j, labelCount (countLabel ρ τ) j δ ≠ 0) →
      (∀ j, labelCount (countLabel ρ τ) j δ = 1) ∧ δ.IsTree)
    (hsum : ∑' c : {c : Execution (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed //
        ∃ j, labelCount (countLabel ρ τ) j
          (Execution.rep (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed c) ≠ 0},
        (countProgramme ρ τ).classWeight ↑F.leaves c = 1) :
    1 ≤ ∑' hit : PosLeaf s F.leaves → Slot s κ w.blocks, ∏ r, slotWeight u mark n hit r := by
  obtain ⟨Φ, hinj, hΦ⟩ := hS.exists_injective_slotData hmain
  rw [← tsum_slotData_weight, ← hsum, tsum_congr hΦ]
  exact tsum_comp_le_tsum_of_injective hinj _

end Classification

/-! ## Step (f) at the record focus -/

section RecordFocus

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {o : Sym}

/-- **Step (f), the classification, at the record focus**: for a point `u` of the type of `F` in
the interpretation `A_#^d`, with the marks `d`, terms without variables different from
`c_0 = n`, whose clauses have one literal at each of their leaves (step (b)) and, when they have
leaves, exactly one leaf with the sign `-` (step (e)), and for any counts `k` of the shapes at
the leaves with the sign `-` and any switching `w`: `1 ≤ Σ_hit ∏_r W(hit⁻¹(r); e_r)`. -/
theorem one_le_tsum_slotWeight_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) (atom : Sym → Atom)
    (k : Sym → ℕ) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n)))))
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hone : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hneg : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∃ a ∈ E.leafSet, s a = .neg ∧
      ∀ b ∈ E.leafSet, s b = .neg → b = a)
    (w : Switching F) :
    1 ≤ ∑' hit : PosLeaf s F.leaves → Slot s (countKind s d atom n k) w.blocks,
      ∏ r, slotWeight u (fun a => d (atom a)) n hit r := by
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
  exact hS.one_le_tsum_slotWeight (fun δ hδ hj => ⟨(hmain δ hδ hj).2.1, (hmain δ hδ hj).2.2⟩) hsum

end RecordFocus

end AtOne

end Contraction
