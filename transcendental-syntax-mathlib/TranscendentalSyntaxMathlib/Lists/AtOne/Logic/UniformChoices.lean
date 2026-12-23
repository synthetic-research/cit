import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ChoiceInteractions

/-!
# Step (c) for the uniform points

Step (c) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6: "Let `ω_J` be the total weight of the clauses of `u` whose set of leaves is
`J`, for each `J` in the partition. Then `∏_J ω_J = 1`; with single leaf parts, in every
interpretation, any choice of one clause for each `J`, with the main clauses, is an accepted
interaction; and the plain terms of the clauses of `u` with literals are record-free." The placed
proof reads, after its first sentence (`Choices`): "In the free interpretation all choices are
accepted, as in step (c) of that proof, and their weights add up to `∏_J ω_J`, which is therefore
`1`, by (a). So, in every interpretation with single leaf parts, the accepted choices and all the
choices have the same total weight `1`, and all choices are accepted. Every clause of `u` with
literals lies in one, whose residual is record-free, by (a), and contains its plain terms."

* **Terms stay in the resolvent** (`term_mem_resolvent`, `within_of_recordFree`): a term of a
  clause in an admissible interaction is not linked, so it is in the resolvent, renamed by its
  instance, with the principal unifier applied; when the residual is record-free, so is the term.
* **The hypotheses of step (c) at the record focus** (`choiceHypotheses_blockTests`): with single
  leaf parts, from step (a) (`recordsCount_blockTests`) and step (b) for `u`.
* **In the free interpretation** (`choices_freePoint`): for a point `u` of the type of `F` in the
  interpretation by `A_y` at every atom, the parts are finitely many and `∏_J ω_J = 1`, and the
  terms of the clauses of `u` with literals are record-free.
* **With single leaf parts** (`acceptedChoice_blockTests`): given step (b) and `∏_J ω_J = 1` for
  `u`, every choice of `u` is accepted with the main clauses of any switching, in any
  interpretation in which `u` is a point of the types of the generated and polar leaves.
* **For uniform points** (`choices_free`, `choices_tight`): the three statements of step (c) for a
  uniform point for a class of interpretations that contains the free interpretation, among them
  the tight interpretations. "In every interpretation" is read as in every interpretation by shapes
  of the class, with leaf parts that match it (`LeafKind.shapes`, `LeafKind.IsGenerated`), as in
  step (a); "with single leaf parts" is `LeafKind.IsSingle` at every leaf.

Package declarations used: `Parts`, `partWeight`, `Choice`, `AcceptedChoice`,
`ChoiceHypotheses`, `ChoiceHypotheses.leafSet_subset`, `IsChoiceOf.exists_main`, `finite_parts`,
`exists_choice_eq`, `tsum_classWeight_eq`, `acceptedChoice_of_tsum` (from `Choices`);
`acceptedChoice_of_fresh`, `prod_partWeight_of_fresh` (from `ChoiceInteractions`);
`freeKind`, `LeafKind.IsVariable`, `LeafKind.IsVariable.isSingle`, `freshArguments_kindMain`,
`Configuration.FreshArguments.prod`, `leafPartition_freePoint` (from `LeafPartition`);
`LeafKind.IsSingle`, `pointAndAux_of_isSingle`, `mainClause_hypotheses`
(from `LeafLinks`); `recordsCount_blockTests`, `exists_accepted_mainClause`, `pointAndAux`,
`mainClause`, `shapeInterpretation`, `shapeInterpretation_mem`, `points_shapeInterpretation`,
`mem_points_kindGenerators`, `LeafKind.shapes`, `LeafKind.IsGenerated` (from `UniformRecords`); `uniformPoints`, `tightInterpretations` (from `Interpretations`); `kindMain`,
`kindAux`, `kindGenerators`, `LeafKind.valid_single_var` (from `RecordedBlockTests`);
`Formula.liesOn_of_mem_points` (from `BlockTests`); `Switching.root`,
`Switching.root_mem_blocks`, `Switching.wellFormed`, `Switching.WellFormed.subset`,
`Switching.leftmost` (from `Switchings`);
`Configuration.RecordFree`, `Configuration.recordFree_mk`, `AvoidsItem` (from `Records`);
`AtOne.Term.Within`, `AtOne.Term.Within.of_subst` (from `Prog/Symbols`). Core declarations used:
`Interaction.Admissible`, `Interaction.resolvent`, `Interaction.unlinked`,
`Interaction.mem_unlinked`, `Interaction.mem_occurrences_of_item_eq_some`,
`Interaction.mem_endpoints`, `Interaction.item_eq_some`, `Interaction.unifier`, `Item.literal?`,
`Term.rename`, `slot`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open scoped ENNReal

universe u v

variable {Sym : Type u} [DecidableEq Sym]

namespace AtOne

/-! ## The terms of a clause stay in the resolvent -/

/-- **A term of a clause in an admissible interaction is in its resolvent**, renamed by its
instance and with the principal unifier applied: only literals are linked. -/
theorem term_mem_resolvent {ι : Type*} {P : ι → Clause Sym} {A : Sym → Prop}
    {δ : TranscendentalSyntax.Interaction ι} (hδ : δ.Admissible P A) {n : ℕ} {i : ι}
    (hn : δ.instances[n]? = some i) {q : ℕ} {t : Term Sym}
    (hq : (P i)[q]? = some (Item.term t)) :
    ∃ μ : ℕ → Term Sym, Item.term ((t.rename (slot n)).subst μ) ∈ δ.resolvent P := by
  have hitem : δ.item P ⟨n, q⟩ = some (Item.term t) := Interaction.item_eq_some.2 ⟨i, hn, hq⟩
  have hlit : δ.literal P ⟨n, q⟩ = none := by
    simp [Interaction.literal, hitem, Item.literal?]
  have hend : (⟨n, q⟩ : Occurrence) ∉ δ.endpoints := by
    intro he
    obtain ⟨l, hl, ho⟩ := Interaction.mem_endpoints.1 he
    obtain ⟨x, y, hx, hy, -⟩ := hδ.complementary l hl
    rcases ho with ho | ho
    · rw [← ho, hlit] at hx
      simp at hx
    · rw [← ho, hlit] at hy
      simp at hy
  refine ⟨(δ.unifier P).getD Term.var, List.mem_filterMap.2 ⟨⟨n, q⟩,
    Interaction.mem_unlinked.2 ⟨Interaction.mem_occurrences_of_item_eq_some hitem, hend⟩, ?_⟩⟩
  simp only [hitem, Option.map_some]
  rfl

/-- **The terms of the clauses of an interaction with a record-free residual are record-free.** -/
theorem within_of_recordFree {m : Sym} {ι : Type*} {P : ι → Clause Sym} {A : Sym → Prop}
    {δ : TranscendentalSyntax.Interaction ι} (hδ : δ.Admissible P A)
    (hrf : (Configuration.mk (δ.resolvent P)).RecordFree m) {n : ℕ} {i : ι}
    (hn : δ.instances[n]? = some i) {t : Term Sym} (ht : Item.term t ∈ P i) :
    AtOne.Term.Within (· ≠ m) t := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 ht
  obtain ⟨μ, hmem⟩ := term_mem_resolvent hδ hn hq
  have h : AtOne.Term.Within (· ≠ m) ((t.rename (slot n)).subst μ) :=
    (Configuration.recordFree_mk m _).1 hrf _ hmem
  exact AtOne.Term.Within.of_subst (AtOne.Term.Within.of_subst h)

/-! ## At the record focus -/

section RecordFocus

variable {m n : Sym} {κ : Sym → LeafKind Sym} {F : Formula Sym}

/-- A switching has a block. -/
theorem _root_.TranscendentalSyntax.ProofNets.Switching.nonempty_blocks (w : Switching F) :
    Nonempty w.blocks :=
  ⟨⟨w.root, w.root_mem_blocks⟩⟩

/-- **The hypotheses of step (c) at the record focus**, with single leaf parts: step (a) from
`recordsCount_blockTests`, and step (b) for `u`, one literal at each of the leaves of a clause and
sets of leaves equal or disjoint. -/
theorem choiceHypotheses_blockTests (hn : n ≠ m) (s : Sym → Sign) (w : Switching F)
    (hF : F.DistinctLeaves) (hκ : ∀ a ∈ F.leaves, (κ a).Valid)
    (hsingle : ∀ a ∈ F.leaves, (κ a).IsSingle) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (kindGenerators m s κ))
    (hb₁ : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hb₂ : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet) :
    ChoiceHypotheses (pointAndAux u (kindAux s κ) w.blocks)
      (fun j : w.blocks => mainClause (kindMain s κ) j.1) (↑F.leaves : Set Sym) s
      (fun j : w.blocks => ∏ i ∈ j.1, kindMain s κ i) := by
  have hρu := pointAndAux_of_isSingle (s := s) w hF hsingle u
  obtain ⟨K₀, -, -, hA, -⟩ := recordsCount_blockTests hn s w hF hκ hu
  obtain ⟨hC, hone⟩ := mainClause_hypotheses (s := s) w hF hsingle
  refine
    { liesOn := by rw [hρu]; exact Formula.liesOn_of_mem_points hu
      single := fun _ => rfl
      heads := hC
      one := hone
      stepA := fun δ hδ hmain => (hA δ hδ hmain).2.1
      atMostOne := ?_
      partition := by rw [hρu]; exact hb₂ }
  rw [hρu]
  intro E hE a
  by_cases ha : 0 < E.literalCount a
  · exact (hb₁ E hE a ha).le
  · omega

/-- The kinds of the free interpretation are valid leaf parts of one literal with a variable as
its argument, and a point of the type of `F` in the free interpretation is a point of the types of
its generated and polar leaves. -/
theorem freeKind_facts {Atom : Type v} {atom : Sym → Atom} {o : Sym} (y : ℕ) (s : Sym → Sign)
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]})))) :
    (∀ a ∈ F.leaves, (freeKind s y a).Valid) ∧ (∀ a ∈ F.leaves, (freeKind s y a).IsVariable) ∧
      u ∈ F.points (RecAccepts m) s (kindGenerators m s (freeKind s y)) := by
  have hshape : ∀ a ∈ F.leaves, (freeKind s y a).shapes =
      (fun _ : Atom => ({[.var y]} : Set (List (Term Sym)))) (atom a) := by
    intro a _
    unfold freeKind
    split_ifs <;> rfl
  have hgen : ∀ a ∈ F.leaves,
      ((freeKind s y a).IsGenerated ↔ s a = (fun _ : Atom => Sign.pos) (atom a)) := by
    intro a _
    unfold freeKind
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => trivial⟩
    · exact ⟨fun h' => False.elim h', fun h' => absurd h' h⟩
  refine ⟨fun a _ => ?_, fun a _ => ?_, ?_⟩
  · unfold freeKind
    split_ifs
    · exact LeafKind.valid_single_var _ y
    · trivial
  · unfold freeKind
    split_ifs
    · exact ⟨y, rfl⟩
    · exact ⟨y, rfl⟩
  · rw [← points_shapeInterpretation (m := m) (o := o) (atom := atom) (s := s)
      (σ := fun _ : Atom => Sign.pos) (𝒬 := fun _ : Atom => ({[.var y]} : Set (List (Term Sym))))
      (κ := freeKind s y) (F := F) hshape hgen]
    exact hu

/-- **Step (c) in the free interpretation** (the theorem "Tight types at F_rec" (LOG-154), being
placed in Paper III (Logic) Section 5.6, step (c) of its proof): for a point `u` of the type of
`F` at `F_rec` in the free interpretation, by `A_y` at every atom, (1) the parts of `u` are finitely
many and their weights `ω_J` multiply to `1`: all the choices are accepted, and their weights add
up to `∏_J ω_J` and to the weight `1` of the classes with a main clause; (2) the terms of the
clauses of `u` with literals are record-free: such a clause is in a choice, whose residual is the
record-free `K₀` of step (a). -/
theorem choices_freePoint {Atom : Type v} {atom : Sym → Atom} {o : Sym} (y : ℕ) (hn : n ≠ m)
    (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]})))) :
    (Finite (Parts u) ∧ ∏ᶠ K : Parts u, partWeight u K.1 = 1) ∧
    (∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∀ t, Item.term t ∈ Configuration.out E →
      AtOne.Term.Within (· ≠ m) t) := by
  classical
  obtain ⟨hκ, hvar, hpts⟩ := freeKind_facts (m := m) (o := o) (atom := atom) y s hu
  have hsingle : ∀ a ∈ F.leaves, (freeKind s y a).IsSingle := fun a ha => (hvar a ha).isSingle
  obtain ⟨hb₁, -, hb₂, -⟩ := leafPartition_freePoint y hn s hF hu
  have hwf := (Switching.leftmost F).wellFormed hF
  have hρu := pointAndAux_of_isSingle (s := s) (Switching.leftmost F) hF hsingle u
  have hD := choiceHypotheses_blockTests hn s (Switching.leftmost F) hF hκ hsingle hpts hb₁ hb₂
  have hfresh : ∀ j : (Switching.leftmost F).blocks,
      (∏ i ∈ j.1, kindMain s (freeKind s y) i).FreshArguments :=
    fun j => Configuration.FreshArguments.prod _ _ fun i hi =>
      freshArguments_kindMain (hvar i (hwf.subset _ j.2 hi))
  obtain ⟨K₀, -, hK₀r, hA, -, hw, -⟩ :=
    recordsCount_blockTests hn s (Switching.leftmost F) hF hκ hpts
  obtain ⟨-, -, -, Γ, hΓ, -, hΓ1, -⟩ :=
    exists_accepted_mainClause hn s (Switching.leftmost F) hF hκ hpts
  have := Switching.nonempty_blocks (Switching.leftmost F)
  have hmainΓ : ∃ j, labelCount (countLabel
      (pointAndAux u (kindAux s (freeKind s y)) (Switching.leftmost F).blocks)
      fun j : (Switching.leftmost F).blocks => mainClause (kindMain s (freeKind s y)) j.1) j Γ ≠ 0 := by
    obtain ⟨j⟩ := ‹Nonempty (Switching.leftmost F).blocks›
    exact ⟨j, by rw [hΓ1 j]; exact one_ne_zero⟩
  refine ⟨?_, fun E hE hne t ht => ?_⟩
  · -- (1) the weights of the parts multiply to `1`
    have key : Finite (Parts (pointAndAux u (kindAux s (freeKind s y))
          (Switching.leftmost F).blocks)) ∧
        ∏ᶠ K : Parts (pointAndAux u (kindAux s (freeKind s y)) (Switching.leftmost F).blocks),
          partWeight (pointAndAux u (kindAux s (freeKind s y)) (Switching.leftmost F).blocks)
            K.1 = 1 := by
      have hfin := finite_parts F.leaves.finite_toSet fun E hE => hD.leafSet_subset hE
      refine ⟨hfin, ?_⟩
      let _ := Fintype.ofFinite (Parts (pointAndAux u (kindAux s (freeKind s y))
        (Switching.leftmost F).blocks))
      rw [finprod_eq_prod_of_fintype]
      exact prod_partWeight_of_fresh hD hfresh ⟨Γ, hΓ, hmainΓ⟩ hw
    rw [hρu] at key
    exact key
  · -- (2) a clause with literals is in an accepted choice, with a record-free residual
    have hE' : pointAndAux u (kindAux s (freeKind s y)) (Switching.leftmost F).blocks E ≠ 0 := by
      rw [hρu]
      exact hE
    obtain ⟨c, hc⟩ := exists_choice_eq hE' hne
    obtain ⟨δ, hδ, hδc⟩ := acceptedChoice_of_fresh hD hfresh ⟨Γ, hΓ, hmainΓ⟩ c
    have hrf : (Configuration.mk (δ.resolvent (countProgramme
        (pointAndAux u (kindAux s (freeKind s y)) (Switching.leftmost F).blocks)
        fun j : (Switching.leftmost F).blocks =>
          mainClause (kindMain s (freeKind s y)) j.1).clause)).RecordFree m := by
      rw [(hA δ hδ (hδc.exists_main hD)).1]
      exact hK₀r
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1
      ((hδc.2 _).2 (Or.inr ⟨⟨E.leafSet, E, hE', rfl, hne⟩, rfl⟩))
    refine within_of_recordFree hδ.admissible hrf hk ?_
    show Item.term t ∈ Configuration.out (c ⟨E.leafSet, E, hE', rfl, hne⟩).1
    rw [hc]
    exact ht

/-- **With single leaf parts, every choice is accepted** (step (c): "with single leaf parts, in
every interpretation, any choice of one clause for each `J`, with the main clauses, is an accepted
interaction"): for a point `u` of the types of the generated and polar leaves with single leaf
parts and any switching, given step (b) and `∏_J ω_J = 1` for `u`, as the free interpretation
gives them for a uniform point, the accepted choices weigh `1` in all, by step (a), and so do all
the choices; as each choice has a positive weight, every choice is accepted. -/
theorem acceptedChoice_blockTests (hn : n ≠ m) (s : Sym → Sign) (w : Switching F)
    (hF : F.DistinctLeaves) (hκ : ∀ a ∈ F.leaves, (κ a).Valid)
    (hsingle : ∀ a ∈ F.leaves, (κ a).IsSingle) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (kindGenerators m s κ))
    (hb₁ : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hb₂ : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    (hprod : Finite (Parts u) ∧ ∏ᶠ K : Parts u, partWeight u K.1 = 1) (c : Choice u) :
    AcceptedChoice (fun j : w.blocks => mainClause (kindMain s κ) j.1) (↑F.leaves : Set Sym) c := by
  have hρu := pointAndAux_of_isSingle (s := s) w hF hsingle u
  have hD := choiceHypotheses_blockTests hn s w hF hκ hsingle hu hb₁ hb₂
  obtain ⟨K₀, -, -, -, -, hw, -⟩ := recordsCount_blockTests hn s w hF hκ hu
  have := Switching.nonempty_blocks w
  have key : ∀ c : Choice (pointAndAux u (kindAux s κ) w.blocks),
      AcceptedChoice (fun j : w.blocks => mainClause (kindMain s κ) j.1)
        (↑F.leaves : Set Sym) c := by
    rw [← hρu] at hprod
    obtain ⟨hfin, hp⟩ := hprod
    let _ := Fintype.ofFinite (Parts (pointAndAux u (kindAux s κ) w.blocks))
    rw [finprod_eq_prod_of_fintype] at hp
    exact acceptedChoice_of_tsum ((tsum_classWeight_eq hD).symm.trans hw) hp.le
  rw [hρu] at key
  exact key c

/-- **Step (c) for uniform points** (the theorem "Tight types at F_rec" (LOG-154), being placed in
Paper III (Logic) Section 5.6, step (c) of its proof): for a uniform point `u` of `F` for a class of
interpretations that contains the free interpretation, (1) the parts of `u` are finitely many and
their weights `ω_J` multiply to `1`; (2) with single leaf parts, in every interpretation by shapes
of the class, with leaf parts that match it, every choice of one clause of `u` for each part is
accepted with the main clauses of any switching; (3) the terms of the clauses of `u` with literals
are record-free. -/
theorem choices_free {Atom : Type v} {atom : Sym → Atom} {o : Sym}
    {Cl : Set (Interpretation Atom Sym)} (y : ℕ)
    (hCl : shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}) ∈ Cl) (hn : n ≠ m)
    (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) :
    (Finite (Parts u) ∧ ∏ᶠ K : Parts u, partWeight u K.1 = 1) ∧
    (∀ (σ : Atom → Sign) (𝒬 : Atom → Set (List (Term Sym))), shapeInterpretation m o σ 𝒬 ∈ Cl →
      ∀ κ : Sym → LeafKind Sym, (∀ a ∈ F.leaves, (κ a).shapes = 𝒬 (atom a)) →
        (∀ a ∈ F.leaves, ((κ a).IsGenerated ↔ s a = σ (atom a))) →
        (∀ a ∈ F.leaves, (κ a).Valid) → (∀ a ∈ F.leaves, (κ a).IsSingle) →
        ∀ (w : Switching F) (c : Choice u),
          AcceptedChoice (fun j : w.blocks => mainClause (kindMain s κ) j.1)
            (↑F.leaves : Set Sym) c) ∧
    (∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∀ t, Item.term t ∈ Configuration.out E →
      AtOne.Term.Within (· ≠ m) t) := by
  have hfree := hu.2 _ hCl
  obtain ⟨h1, h3⟩ := choices_freePoint y hn s hF hfree
  obtain ⟨hb₁, -, hb₂, -⟩ := leafPartition_freePoint y hn s hF hfree
  exact ⟨h1, fun σ 𝒬 hI κ hshape hgen hκ hsingle w c =>
    acceptedChoice_blockTests hn s w hF hκ hsingle
      (mem_points_kindGenerators hI hshape hgen hu) hb₁ hb₂ h1 c, h3⟩

/-- **Step (c) for the uniform points of the theorem "Tight types at F_rec"** (LOG-154), being
placed in Paper III (Logic) Section 5.6: for a uniform point `u` of `F` at `F_rec` with the tight
interpretations, the weights `ω_J` of the parts multiply to `1`; with single leaf parts, in every
interpretation by shapes, with leaf parts that match it, every choice is accepted; and the terms
of the clauses of `u` with literals are record-free. -/
theorem choices_tight {Atom : Type v} {atom : Sym → Atom} {o : Sym} (hn : n ≠ m)
    (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F) :
    (Finite (Parts u) ∧ ∏ᶠ K : Parts u, partWeight u K.1 = 1) ∧
    (∀ (σ : Atom → Sign) (𝒬 : Atom → Set (List (Term Sym))) (κ : Sym → LeafKind Sym),
      (∀ a ∈ F.leaves, (κ a).shapes = 𝒬 (atom a)) →
        (∀ a ∈ F.leaves, ((κ a).IsGenerated ↔ s a = σ (atom a))) →
        (∀ a ∈ F.leaves, (κ a).Valid) → (∀ a ∈ F.leaves, (κ a).IsSingle) →
        ∀ (w : Switching F) (c : Choice u),
          AcceptedChoice (fun j : w.blocks => mainClause (kindMain s κ) j.1)
            (↑F.leaves : Set Sym) c) ∧
    (∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∀ t, Item.term t ∈ Configuration.out E →
      AtOne.Term.Within (· ≠ m) t) := by
  obtain ⟨h1, h2, h3⟩ := choices_free 0 (shapeInterpretation_mem m o _ _) hn s hF hu
  exact ⟨h1, fun σ 𝒬 κ => h2 σ 𝒬 (shapeInterpretation_mem m o σ 𝒬) κ, h3⟩

end RecordFocus

end AtOne

end Contraction
