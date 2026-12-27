import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.PartnerColouring
import TranscendentalSyntaxMathlib.Lists.AtOne.ProgrammeSums
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Graded

/-!
# Classes and series under the colouring by partners

Paper I (Structure) at main 53df42cb, Theorem 6.20 (STR-120), *Full abstraction for weights*: the
step towards the first part of its proof that
`TranscendentalSyntaxMathlib.Lists.AtOne.Prog.PartnerColouring` begins. For a context `W` and an
inside `X` whose groups are trivial, every literal of `X` required, the classes of the coloured
union `W# + X#` accepted on all symbols are those of `W + X` accepted on all symbols, with the
same groupoid weights and degrees and with residuals that are variants read over the colours, so
the two graded weighted executions agree. The items are labelled as in that module.

* **Isomorphisms** (K2; `liftIso`, `autEquiv`, `autCard_decolour`, `isomorphic_decolour_iff`):
  between accepted coloured interactions, an isomorphism on the instances of the decolourings is
  one of the coloured interactions, as the colours are read off the links, which it keeps. So two
  accepted coloured interactions are isomorphic exactly when their decolourings are, and their
  automorphisms are those of their decolourings.
* **Labelled lists read over the colours** (`origClause`, `decolourClause`,
  `variant_origClause`, `variant_of_origClause`): reading every symbol along `orig` keeps and
  reflects variants.
* **Classes** (K1, K2; `acceptedEquiv`, `classEquiv`): decolouring is a bijection of the accepted
  interactions, with the colouring by partners as its inverse, and of their classes.
* **Weights and degrees** (K3; `groupoidWeight_rep_classEquiv`, `classDegree_classEquiv`): with
  the weight and the degree of a coloured index those of its index, corresponding classes have
  the same groupoid weights and degrees.
* **Residuals** (K4; `residualWith_union`, `residual_variant_origClause`, `residual_classEquiv`):
  under completeness on all symbols the unlinked occurrences hold terms, whose colouring does not
  see the heads, so the residual of an accepted coloured interaction is a variant of the residual
  of its decolouring read over the colours; their principal unifiers differ by `orig` (the
  package's `AtOne.principal_mapSymbols`).
* **The series** (K5; `gradedWeightedExecution_colour`): at every degree `n` and residual `R`, the
  graded weighted execution of `W# + X#` on all symbols at `R` read over the colours is that of
  `W + X` on all symbols at `R`. The weights and degrees of the indices are arbitrary, with no
  bound on the degrees of either side (S7). At a residual that is a variant of no `origClause R`,
  the coefficient of `W# + X#` is `0`: by `residual_classEquiv`, the residual of every accepted
  coloured class is a variant of one. PR 4b of the design adds that corollary.

Core declarations used: `Programme.union`, `Programme.values`, `Programme.Accepted`,
`Programme.Complete`, `Programme.residual`, `Programme.residualWith`,
`Programme.residualWith_instantiate`, `Programme.labelledAt`, `Programme.literal_labels_eq_some`,
`ProgrammeExecution`, `ProgrammeExecution.mk`, `ProgrammeExecution.rep`,
`ProgrammeExecution.mk_rep`, `ProgrammeExecution.rep_accepted`, `ProgrammeExecution.isomorphic_rep`,
`ProgrammeExecution.residual`, `ProgrammeExecution.residual_mk`, `LabelledItem.ext`,
`LabelledItem.instantiate`, `LabelledClause.instantiate`, `LabelledClause.InstanceOf`,
`LabelledClause.Variant`, `LabelledClause.Variant.symm`, `LabelledClause.Variant.trans`,
`Interaction.Isomorphic`, `Interaction.literal`, `Interaction.equations`, `Interaction.unlinked`,
`Interaction.reindex`, `Interaction.reindex_instances`, `Interaction.equations_reindex`,
`Interaction.unlinked_reindex`, `Interaction.solvable_iff_unifier`, `Interaction.unifier_principal`,
`Interaction.mem_unlinked`, `Interaction.Linked.right_mem_endpoints`. Package declarations used:
`InstanceIso`, `InstanceIso.ext`, `InstanceIso.autCard`, `InstanceIso.reindex`, `LinksAtInstances`,
`AtOne.inst_lt_of_linksAtInstances`, `isomorphic_iff_nonempty_instanceIso`,
`linksAtInstances_of_admissible`, `interactionWeight`, `groupoidWeight`,
`groupoidWeight_eq_of_isomorphic`, `interactionDegree`, `interactionDegree_eq`, `classDegree`,
`gradedWeightedExecution`, `AtOne.length_instances_reindex`, and from
`TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Symbols` `AtOne.principal_mapSymbols`,
`AtOne.Equation.mapSymbols`, `AtOne.Term.mapSymbols`, `AtOne.Term.mapSymbols_mapSymbols`,
`AtOne.Term.mapSymbols_id`.
-/

namespace Contraction.PartnerColouring

open TranscendentalSyntax FiniteUnification
open AtOne hiding Programme
open scoped ENNReal

universe u v

/-! ## Isomorphisms -/

section Isomorphisms

open Classical

/-- An isomorphism on the instances keeps the side of each instance. -/
theorem leftAt_iso {α β : Type v} {ε ε' : Interaction (α ⊕ β)} (f : InstanceIso ε ε')
    (n : Fin ε.instances.length) : leftAt ε' (f.toEquiv n) = leftAt ε n := by
  have h := f.index_eq n
  simp only [Fin.getElem_fin] at h
  simp only [leftAt, List.getElem?_eq_getElem (f.toEquiv n).2, List.getElem?_eq_getElem n.2, h]

variable {S : Type u} {ι κ : Type v} {X : Programme ι S} {W : Programme κ S}

/-- The bits are kept by isomorphisms on the instances, when links join instances. -/
theorem outerBit_iso {ε ε' : Interaction (κ ⊕ ι)} (f : InstanceIso ε ε')
    (hε : LinksAtInstances ε) (hε' : LinksAtInstances ε') (c : Clause S)
    (n : Fin ε.instances.length) (k : ℕ) :
    outerBit ε' c (f.toEquiv n) k = outerBit ε c n k := by
  unfold outerBit
  rw [decide_eq_decide, leftAt_iso f n]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨o', hl, hne⟩
    obtain ⟨m, hm⟩ :
        ∃ m, f.toEquiv m = ⟨o'.inst, inst_lt_of_linksAtInstances hε' hl.right_mem_endpoints⟩ :=
      ⟨_, f.toEquiv.apply_symm_apply _⟩
    refine ⟨⟨m, o'.pos⟩, (f.linked_iff n m k o'.pos).2 ?_, ?_⟩
    · rw [hm]
      exact hl
    · show leftAt ε m ≠ leftAt ε n
      rw [← leftAt_iso f m, hm]
      exact hne
  · rintro ⟨o', hl, hne⟩
    have hm := inst_lt_of_linksAtInstances hε hl.right_mem_endpoints
    refine ⟨⟨f.toEquiv ⟨o'.inst, hm⟩, o'.pos⟩, (f.linked_iff n ⟨o'.inst, hm⟩ k o'.pos).1 hl, ?_⟩
    show leftAt ε' (f.toEquiv ⟨o'.inst, hm⟩) ≠ leftAt ε n
    rw [leftAt_iso f]
    exact hne

/-- Decolouring keeps the number of instances. -/
theorem length_decolour (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) :
    (decolour δ).instances.length = δ.instances.length :=
  length_instances_reindex _ δ

/-- An isomorphism on the instances of the decolourings of two accepted coloured interactions
keeps their coloured indices. -/
theorem getElem?_iso (hX : ∀ a, X.requirement a)
    {δ δ' : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ)
    (h' : ((context W).union (inside X)).Accepted (fun _ => True) δ')
    (g : InstanceIso (decolour δ) (decolour δ')) (n : Fin (decolour δ).instances.length) :
    δ'.instances[(g.toEquiv n : ℕ)]? = δ.instances[(n : ℕ)]? := by
  obtain ⟨hε, -⟩ := (accepted_union_iff hX).1 h
  obtain ⟨hε', -⟩ := (accepted_union_iff hX).1 h'
  have hn : (n : ℕ) < δ.instances.length := length_decolour δ ▸ n.2
  have hgn : (g.toEquiv n : ℕ) < δ'.instances.length := length_decolour δ' ▸ (g.toEquiv n).2
  rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hgn]
  congr 1
  have hi : decolourIndex δ'.instances[(g.toEquiv n : ℕ)] = decolourIndex δ.instances[(n : ℕ)] := by
    have h1 := g.index_eq n
    simp only [Fin.getElem_fin] at h1
    have h2 : (decolour δ').instances[(g.toEquiv n : ℕ)]? = (decolour δ).instances[(n : ℕ)]? := by
      rw [List.getElem?_eq_getElem (g.toEquiv n).2, List.getElem?_eq_getElem n.2, h1]
    have h3 : δ'.instances[(g.toEquiv n : ℕ)]?.map decolourIndex =
        δ.instances[(n : ℕ)]?.map decolourIndex := by
      simpa only [decolour, Interaction.reindex_instances, List.getElem?_map] using h2
    rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hgn] at h3
    exact Option.some.inj h3
  apply eq_of_decolourIndex_eq hi
  intro k
  rw [← outerBit_decolour hX h' (List.getElem?_eq_getElem hgn) k,
    ← outerBit_decolour hX h (List.getElem?_eq_getElem hn) k, hi]
  exact outerBit_iso g (linksAtInstances_of_admissible hε.admissible)
    (linksAtInstances_of_admissible hε'.admissible) _ n k

/-- **Isomorphisms lift along decolouring** (K2): between accepted coloured interactions, an
isomorphism on the instances of the decolourings is one of the coloured interactions, as the
colours are read off the links, which it keeps. -/
def liftIso (hX : ∀ a, X.requirement a) {δ δ' : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ)
    (h' : ((context W).union (inside X)).Accepted (fun _ => True) δ')
    (g : InstanceIso (decolour δ) (decolour δ')) : InstanceIso δ δ' where
  toEquiv :=
    (finCongr (length_decolour δ).symm).trans (g.toEquiv.trans (finCongr (length_decolour δ')))
  index_eq n := by
    have h1 := getElem?_iso hX h h' g (Fin.cast (length_decolour δ).symm n)
    simp only [Fin.val_cast] at h1
    simp only [Fin.getElem_fin, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    exact h1
  linked_iff n m p q :=
    g.linked_iff (Fin.cast (length_decolour δ).symm n) (Fin.cast (length_decolour δ).symm m) p q

/-- The automorphisms of an accepted coloured interaction are those of its decolouring. -/
def autEquiv (hX : ∀ a, X.requirement a) {δ : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ) :
    InstanceIso δ δ ≃ InstanceIso (decolour δ) (decolour δ) where
  toFun := InstanceIso.reindex decolourIndex
  invFun := liftIso hX h h
  left_inv _ := InstanceIso.ext (Equiv.ext fun _ => Fin.ext rfl)
  right_inv _ := InstanceIso.ext (Equiv.ext fun _ => Fin.ext rfl)

/-- **Equal automorphism groups** (K2). -/
theorem autCard_decolour (hX : ∀ a, X.requirement a)
    {δ : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ) :
    InstanceIso.autCard (decolour δ) = InstanceIso.autCard δ :=
  (Nat.card_congr (autEquiv hX h)).symm

/-- **Isomorphisms** (K2): two accepted coloured interactions are isomorphic exactly when their
decolourings are. -/
theorem isomorphic_decolour_iff (hX : ∀ a, X.requirement a)
    {δ δ' : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ)
    (h' : ((context W).union (inside X)).Accepted (fun _ => True) δ') :
    Interaction.Isomorphic (decolour δ) (decolour δ') ↔ Interaction.Isomorphic δ δ' := by
  obtain ⟨hε, -⟩ := (accepted_union_iff hX).1 h
  obtain ⟨hε', -⟩ := (accepted_union_iff hX).1 h'
  rw [isomorphic_iff_nonempty_instanceIso (linksAtInstances_of_admissible hε.admissible)
      (linksAtInstances_of_admissible hε'.admissible),
    isomorphic_iff_nonempty_instanceIso (linksAtInstances_of_admissible h.admissible)
      (linksAtInstances_of_admissible h'.admissible)]
  exact ⟨fun ⟨g⟩ => ⟨liftIso hX h h' g⟩, fun ⟨f⟩ => ⟨InstanceIso.reindex decolourIndex f⟩⟩

end Isomorphisms

/-! ## Labelled lists read over the colours -/

section Variants

variable {S : Type u} {S' : Type v}

/-- On a labelled term, the map of heads plays no part. -/
theorem mapLabelled_congr_of_term {h h' : Sign → S → Sign × S'} {ψ : S → S'}
    {l : LabelledItem S} {t : Term S} (hl : l.label = .term t) :
    mapLabelled h ψ l = mapLabelled h' ψ l := by
  obtain ⟨σ, hσ⟩ := l.isInstance
  rw [hl] at hσ
  apply LabelledItem.ext
  · show mapItem h ψ l.value = mapItem h' ψ l.value
    rw [← hσ]
    rfl
  · show mapItem h ψ l.label = mapItem h' ψ l.label
    rw [hl]
    rfl

/-- An instance of a labelled list stays one when both are mapped item by item. -/
theorem instanceOf_map {h : Sign → S → Sign × S'} {ψ : S → S'} {R R' : LabelledClause S}
    (hR : LabelledClause.InstanceOf R R') :
    LabelledClause.InstanceOf (R.map (mapLabelled h ψ)) (R'.map (mapLabelled h ψ)) := by
  obtain ⟨ρ, hρ⟩ := hR
  refine ⟨fun y => Term.mapSymbols ψ (ρ y), ?_⟩
  have e : LabelledClause.instantiate (fun y => Term.mapSymbols ψ (ρ y)) (R.map (mapLabelled h ψ)) =
      (LabelledClause.instantiate ρ R).map (mapLabelled h ψ) := by
    simp only [LabelledClause.instantiate, List.map_map, Function.comp_def,
      mapLabelled_instantiate]
  rw [e]
  exact hρ.map _

/-- A labelled list over the symbols, read over the colours: every symbol along `orig`. -/
def origClause (R : LabelledClause S) : LabelledClause (Colour S) :=
  R.map (mapLabelled (fun s f => (s, Colour.orig f)) Colour.orig)

/-- A labelled list over the colours, read back over the symbols. -/
def decolourClause (R : LabelledClause (Colour S)) : LabelledClause S :=
  R.map (mapLabelled (fun s f => (s, f.decolour)) Colour.decolour)

/-- A term read over the colours decolours to itself. -/
theorem mapSymbols_decolour_orig (t : Term S) :
    Term.mapSymbols Colour.decolour (Term.mapSymbols Colour.orig t) = t := by
  rw [Term.mapSymbols_mapSymbols]
  exact Term.mapSymbols_id t

/-- An item read over the colours decolours to itself. -/
theorem mapItem_decolour_orig (x : Item S) :
    mapItem (fun s f => (s, Colour.decolour f)) Colour.decolour
      (mapItem (fun s f => (s, Colour.orig f)) Colour.orig x) = x := by
  cases x with
  | term t => exact congrArg Item.term (mapSymbols_decolour_orig t)
  | literal a =>
    obtain ⟨s, f, t⟩ := a
    show Item.literal ⟨s, f, Term.mapSymbols Colour.decolour (Term.mapSymbols Colour.orig t)⟩ = _
    rw [mapSymbols_decolour_orig]

/-- A labelled list read over the colours decolours to itself. -/
theorem decolourClause_origClause (R : LabelledClause S) : decolourClause (origClause R) = R := by
  rw [decolourClause, origClause, List.map_map]
  conv_rhs => rw [← List.map_id R]
  exact List.map_congr_left fun l _ =>
    LabelledItem.ext (mapItem_decolour_orig l.value) (mapItem_decolour_orig l.label)

/-- **Variants are kept along `orig`.** -/
theorem variant_origClause {R R' : LabelledClause S} (h : LabelledClause.Variant R R') :
    LabelledClause.Variant (origClause R) (origClause R') :=
  ⟨instanceOf_map h.1, instanceOf_map h.2⟩

/-- **Variants are reflected along `orig`.** -/
theorem variant_of_origClause {R R' : LabelledClause S}
    (h : LabelledClause.Variant (origClause R) (origClause R')) :
    LabelledClause.Variant R R' := by
  have h₁ : LabelledClause.InstanceOf (decolourClause (origClause R))
      (decolourClause (origClause R')) := instanceOf_map h.1
  have h₂ : LabelledClause.InstanceOf (decolourClause (origClause R'))
      (decolourClause (origClause R)) := instanceOf_map h.2
  rw [decolourClause_origClause, decolourClause_origClause] at h₁
  rw [decolourClause_origClause, decolourClause_origClause] at h₂
  exact ⟨h₁, h₂⟩

end Variants

/-! ## Classes, weights and residuals -/

section Classes

variable {S : Type u} {ι κ : Type v} {W : Programme κ S} {X : Programme ι S}

variable (W X) in
/-- The accepted coloured interactions and the accepted interactions, by decolouring (K1). -/
noncomputable def acceptedEquiv (hX : ∀ a, X.requirement a) :
    {δ // ((context W).union (inside X)).Accepted (fun _ => True) δ} ≃
      {ε // (W.union X).Accepted (fun _ => True) ε} where
  toFun δ := ⟨decolour δ.1, ((accepted_union_iff hX).1 δ.2).1⟩
  invFun ε := ⟨colour W X ε.1, accepted_colour hX ε.2⟩
  left_inv δ := Subtype.ext (colour_decolour hX δ.2)
  right_inv ε := Subtype.ext (decolour_colour ε.1)

variable (W X) in
/-- **The classes of the coloured union are those of the union** (K1, K2), by decolouring. -/
noncomputable def classEquiv (hX : ∀ a, X.requirement a) :
    ProgrammeExecution ((context W).union (inside X)) (fun _ => True) ≃
      ProgrammeExecution (W.union X) (fun _ => True) :=
  Quotient.congr (acceptedEquiv W X hX) fun δ δ' => (isomorphic_decolour_iff hX δ.2 δ'.2).symm

/-- The class of an accepted coloured interaction goes to the class of its decolouring. -/
theorem classEquiv_mk (hX : ∀ a, X.requirement a)
    (δ : Interaction (ContextIndex W ⊕ InsideIndex X))
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ) :
    classEquiv W X hX (ProgrammeExecution.mk _ _ δ h) =
      ProgrammeExecution.mk _ _ (decolour δ) ((accepted_union_iff hX).1 h).1 :=
  rfl

/-- A class goes to the class of the decolouring of its representative. -/
theorem classEquiv_eq (hX : ∀ a, X.requirement a)
    (c : ProgrammeExecution ((context W).union (inside X)) (fun _ => True)) :
    classEquiv W X hX c = ProgrammeExecution.mk _ _ (decolour (ProgrammeExecution.rep _ _ c))
      ((accepted_union_iff hX).1 (ProgrammeExecution.rep_accepted _ _ c)).1 :=
  (congrArg (classEquiv W X hX) (ProgrammeExecution.mk_rep _ _ c).symm).trans
    (classEquiv_mk hX _ _)

/-- The decolouring of the representative of a class is isomorphic to the representative of
its image. -/
theorem isomorphic_rep_classEquiv (hX : ∀ a, X.requirement a)
    (c : ProgrammeExecution ((context W).union (inside X)) (fun _ => True)) :
    Interaction.Isomorphic (decolour (ProgrammeExecution.rep _ _ c))
      (ProgrammeExecution.rep _ _ (classEquiv W X hX c)) := by
  rw [classEquiv_eq hX c]
  exact ProgrammeExecution.isomorphic_rep _ _ _ _

/-- With each coloured index weighted as its index, decolouring keeps the interaction weight. -/
theorem interactionWeight_decolour (w : κ ⊕ ι → ℝ≥0∞)
    (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) :
    interactionWeight (fun y => w (decolourIndex y)) δ = interactionWeight w (decolour δ) := by
  simp only [interactionWeight, decolour, Interaction.reindex_instances, List.map_map,
    Function.comp_def]

/-- With each coloured index of the degree of its index, decolouring keeps the degree. -/
theorem interactionDegree_decolour (deg : κ ⊕ ι → ℕ)
    (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) :
    interactionDegree (fun y => deg (decolourIndex y)) δ = interactionDegree deg (decolour δ) := by
  simp only [interactionDegree, decolour, Interaction.reindex_instances, List.map_map,
    Function.comp_def]

/-- With each coloured index weighted as its index, decolouring keeps the groupoid weight of an
accepted coloured interaction. -/
theorem groupoidWeight_decolour (hX : ∀ a, X.requirement a) (w : κ ⊕ ι → ℝ≥0∞)
    {δ : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ) :
    groupoidWeight (fun y => w (decolourIndex y)) δ = groupoidWeight w (decolour δ) := by
  rw [groupoidWeight, groupoidWeight, interactionWeight_decolour, autCard_decolour hX h]

/-- **Weights are kept class by class** (K3). -/
theorem groupoidWeight_rep_classEquiv (hX : ∀ a, X.requirement a) (w : κ ⊕ ι → ℝ≥0∞)
    (c : ProgrammeExecution ((context W).union (inside X)) (fun _ => True)) :
    groupoidWeight w (ProgrammeExecution.rep _ _ (classEquiv W X hX c)) =
      groupoidWeight (fun y => w (decolourIndex y)) (ProgrammeExecution.rep _ _ c) := by
  have hc := ProgrammeExecution.rep_accepted _ _ c
  rw [groupoidWeight_decolour hX w hc]
  exact groupoidWeight_eq_of_isomorphic
    (linksAtInstances_of_admissible ((accepted_union_iff hX).1 hc).1.admissible)
    (linksAtInstances_of_admissible (ProgrammeExecution.rep_accepted _ _ _).admissible)
    (isomorphic_rep_classEquiv hX c)

/-- The labelled item at an occurrence over `W# + X#` is the one over `W + X` in the
decolouring, mapped with the heads of its side and bit. -/
theorem labelledAt_union (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) (o : Occurrence) :
    ((context W).union (inside X)).labelledAt δ o =
      ((W.union X).labelledAt (decolour δ) o).map
        (mapLabelled (sideHead (leftAt δ o.inst) (outerAt δ o)) Colour.orig) := by
  simp only [Programme.labelledAt, decolour, Interaction.reindex_instances, List.getElem?_map,
    leftAt, outerAt]
  cases δ.instances[o.inst]? with
  | none => rfl
  | some y =>
    dsimp only [Option.bind, Option.map, Option.getD]
    rw [clauses_union]
    simp only [mapLabelledClause, List.getElem?_mapIdx]
    cases y <;> rfl

/-- Over `W# + X#` an interaction has the unlinked occurrences of its decolouring over `W + X`. -/
theorem unlinked_union (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) :
    δ.unlinked ((context W).union (inside X)).values =
      (decolour δ).unlinked (W.union X).values := by
  rw [unlinked_mapClause values_union, decolour, Interaction.unlinked_reindex
    (P := fun y => (W.union X).values (decolourIndex y)) (fun _ => rfl)]

/-- Under completeness on all symbols, with every literal required, unlinked occurrences hold
terms. -/
theorem exists_label_eq_term {ι' : Type*} {Y : Programme ι' S} (hY : ∀ a, Y.requirement a)
    {ε : Interaction ι'} (hc : Y.Complete (fun _ => True) ε) {o : Occurrence}
    (ho : o ∈ ε.unlinked Y.values) {l : LabelledItem S} (hl : Y.labelledAt ε o = some l) :
    ∃ t, l.label = .term t := by
  cases hlab : l.label with
  | term t => exact ⟨t, rfl⟩
  | literal b =>
    exact absurd (hc o b (Programme.literal_labels_eq_some.mpr ⟨l, hl, hlab⟩) ⟨trivial, hY b⟩)
      (Interaction.mem_unlinked.mp ho).2

/-- **The coloured residual is the residual read over the colours** (K4): under completeness the
unlinked occurrences hold terms, whose colouring does not see the heads. -/
theorem residualWith_union (hX : ∀ a, X.requirement a)
    {δ : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (hc : (W.union X).Complete (fun _ => True) (decolour δ)) (μ : ℕ → Term S) :
    ((context W).union (inside X)).residualWith δ (fun v => Term.mapSymbols Colour.orig (μ v)) =
      origClause ((W.union X).residualWith (decolour δ) μ) := by
  unfold Programme.residualWith origClause
  rw [unlinked_union, List.map_filterMap]
  refine List.filterMap_congr rfl fun o ho => ?_
  rw [labelledAt_union]
  cases hl : (W.union X).labelledAt (decolour δ) o with
  | none => rfl
  | some l =>
    obtain ⟨t, ht⟩ := exists_label_eq_term (fun a => Or.inr (hX a)) hc ho hl
    simp only [Option.map_some, mapLabelled_instantiate]
    rw [mapLabelled_congr_of_term (h := sideHead (leftAt δ o.inst) (outerAt δ o))
      (h' := fun s f => (s, Colour.orig f)) ht]

/-- **Degrees are kept class by class** (K3). -/
theorem classDegree_classEquiv (hX : ∀ a, X.requirement a) (deg : κ ⊕ ι → ℕ)
    (c : ProgrammeExecution ((context W).union (inside X)) (fun _ => True)) :
    classDegree _ _ deg (classEquiv W X hX c) =
      classDegree _ _ (fun y => deg (decolourIndex y)) c := by
  have hε := ((accepted_union_iff hX).1 (ProgrammeExecution.rep_accepted _ _ c)).1
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible hε.admissible)
    (linksAtInstances_of_admissible (ProgrammeExecution.rep_accepted _ _ _).admissible)).1
    (isomorphic_rep_classEquiv hX c)
  rw [classDegree, classDegree, interactionDegree_decolour]
  exact interactionDegree_eq f

variable [DecidableEq S]

/-- **Residuals** (K4): the residual of an accepted coloured interaction is a variant of the
residual of its decolouring, read over the colours. Their principal unifiers differ by `orig`. -/
theorem residual_variant_origClause (hX : ∀ a, X.requirement a)
    {δ : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ) :
    LabelledClause.Variant (((context W).union (inside X)).residual δ)
      (origClause ((W.union X).residual (decolour δ))) := by
  obtain ⟨hε, -⟩ := (accepted_union_iff hX).1 h
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.mp hε.solvable
  obtain ⟨μ', hμ'⟩ := Interaction.solvable_iff_unifier.mp h.solvable
  have hp := principal_mapSymbols Colour.orig_injective (Interaction.unifier_principal hμ)
  have hp' := Interaction.unifier_principal hμ'
  have heq : δ.equations ((context W).union (inside X)).values =
      ((decolour δ).equations (W.union X).values).map (Equation.mapSymbols Colour.orig) := by
    rw [equations_mapClause values_union, decolour, Interaction.equations_reindex
      (P := fun y => (W.union X).values (decolourIndex y)) (fun _ => rfl)]
  rw [heq] at hp'
  obtain ⟨θ, hθ⟩ := hp.2 μ' hp'.1
  obtain ⟨θ', hθ'⟩ := hp'.2 _ hp.1
  unfold TranscendentalSyntax.Programme.residual
  rw [hμ, hμ', Option.getD_some, Option.getD_some, ← residualWith_union hX hε.complete]
  refine ⟨⟨θ', ?_⟩, ⟨θ, ?_⟩⟩
  · rw [Programme.residualWith_instantiate]
    exact List.Perm.of_eq (congrArg (((context W).union (inside X)).residualWith δ)
      (funext fun v => (hθ' v).symm))
  · rw [Programme.residualWith_instantiate]
    exact List.Perm.of_eq (congrArg (((context W).union (inside X)).residualWith δ)
      (funext fun v => (hθ v).symm))

/-- **Residuals class by class** (K4). -/
theorem residual_classEquiv (hX : ∀ a, X.requirement a)
    (c : ProgrammeExecution ((context W).union (inside X)) (fun _ => True)) :
    LabelledClause.Variant (ProgrammeExecution.residual _ _ c)
      (origClause (ProgrammeExecution.residual _ _ (classEquiv W X hX c))) := by
  refine (residual_variant_origClause hX (ProgrammeExecution.rep_accepted _ _ c)).trans
    (variant_origClause ?_)
  rw [classEquiv_eq hX c]
  exact ProgrammeExecution.residual_mk _ _ _ _

/-- **The series** (K5): at every degree `n` and residual `R`, the graded weighted execution of
the coloured union on all colours, at `R` read over the colours, is that of the union on all
symbols, with the weights and degrees of the indices. -/
theorem gradedWeightedExecution_colour (hX : ∀ a, X.requirement a) (w : κ ⊕ ι → ℝ≥0∞)
    (deg : κ ⊕ ι → ℕ) (n : ℕ) (R : LabelledClause S) :
    gradedWeightedExecution ((context W).union (inside X)) (fun y => w (decolourIndex y))
        (fun y => deg (decolourIndex y)) (fun _ => True) n (origClause R) =
      gradedWeightedExecution (W.union X) w deg (fun _ => True) n R := by
  unfold gradedWeightedExecution
  have hP : ∀ c : ProgrammeExecution ((context W).union (inside X)) (fun _ => True),
      (LabelledClause.Variant (ProgrammeExecution.residual _ _ c) (origClause R) ∧
        classDegree _ _ (fun y => deg (decolourIndex y)) c = n) ↔
      (LabelledClause.Variant (ProgrammeExecution.residual _ _ (classEquiv W X hX c)) R ∧
        classDegree _ _ deg (classEquiv W X hX c) = n) := fun c => by
    rw [classDegree_classEquiv hX deg c]
    exact and_congr ⟨fun h => variant_of_origClause ((residual_classEquiv hX c).symm.trans h),
      fun h => (residual_classEquiv hX c).trans (variant_origClause h)⟩ Iff.rfl
  rw [← Equiv.tsum_eq ((classEquiv W X hX).subtypeEquiv hP)]
  exact tsum_congr fun c => (groupoidWeight_rep_classEquiv hX w c.1).symm

end Classes

end Contraction.PartnerColouring
