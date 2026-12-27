import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.PartnerColouring
import TranscendentalSyntaxMathlib.Lists.AtOne.ProgrammeSums
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Degrees

/-!
# The pieces at the inner colours

Paper I (Structure) at main 53df42cb, Theorem 6.20 (STR-120), *Full abstraction for weights*: a
step towards its soundness, the "if" of (1), through the identity of Lemma A.15 (STR-255). Let
`X` be a programme whose values are a family `P`. Staging the coloured inside `X#` (`inside X`)
at the inner colours gives one labelled list for each *piece*, a class of `X#` accepted on the
inner colours. The proof of Lemma A.15 reads the *objects* of `X^*`: the interactions over `X`
admissible on all symbols, connected and solvable, whose classes are the elements of the core's
`Execution P (fun _ => True) .all`. This module proves that the pieces are the objects, with
their weights and degrees, and that the values of the residual of a piece are a variant of the
resolvent of its object, with every literal coloured outer. The items are labelled E1 to E7, as
in the plan of the proof; S1, S2 and S6 are those of
`TranscendentalSyntaxMathlib.Lists.AtOne.Prog.PartnerColouring`.

* **The colouring at unlinked positions** (E1; `unlinkedBit`, `colourUnlinked`,
  `decolourInside`): a position of an instance is outer when it holds a literal that no link
  reaches. Decolouring reindexes along `(i, χ) ↦ i`, the links kept.
* **Acceptance** (E2; `admissible_inside_iff`, `solvable_inside_iff`, `accepted_inside_iff`): an
  interaction over `X#` is accepted on the inner colours exactly when its decolouring is accepted
  on all symbols with no completion over `P` and every bit says whether its position holds a
  literal that no link reaches (`UnlinkedRead`). Two literals of `X#` are complementary exactly
  when the literals are and both positions are inner (S1, S2 on one side), so links join inner
  positions; `X#` requires every literal, so completeness on the inner colours links every inner
  literal.
* **The inverse** (E3; `decolourInside_colourUnlinked`, `accepted_colourUnlinked`,
  `colourUnlinked_decolourInside`): decolouring undoes the colouring, and on accepted pieces the
  colouring undoes decolouring. As in S6, the outer positions are chosen among the literal
  positions only.
* **Isomorphisms** (E4; `liftIsoInside`, `autCard_decolourInside`,
  `isomorphic_decolourInside_iff`): an isomorphism on the instances of the decolourings of two
  accepted pieces keeps the indices and the links, hence the linked positions and the bits, so it
  is one of the pieces.
* **The classes** (E5; `innerClassEquiv`): the pieces and the objects, by decolouring.
* **Weights and degrees** (E6; `hiddenWeight_innerClassEquiv`, `classDegree_innerClassEquiv`):
  with each coloured index weighted as its index and of its degree, a piece has the groupoid
  weight and the degree of its object.
* **Residuals** (E7; `outerClause`, `variant_outerClause`, `values_hide_variant_outerClause`):
  the values of the hiding at a piece are a variant of the resolvent of its object, with every
  literal coloured outer. The unlinked positions of an accepted piece are outer, and the colouring
  of a term does not see the heads; the principal unifiers differ by `orig`
  (`AtOne.principal_mapSymbols`).

Core declarations used: `Programme.values`, `Programme.labels`, `Programme.hide`,
`Programme.Accepted`, `Programme.Required`,
`Programme.literal_labels_of_values`, `Programme.literal_values_of_labels`, `ProgrammeExecution`,
`ProgrammeExecution.mk`, `ProgrammeExecution.rep`, `ProgrammeExecution.mk_rep`,
`ProgrammeExecution.rep_accepted`, `ProgrammeExecution.residual_values`, `Execution`,
`Execution.mk`, `Execution.rep`, `Execution.rep_accepted`, `Execution.isomorphic_rep`,
`Execution.resolvent`, `Execution.resolvent_mk_variant`, `Interaction.Accepted`,
`Interaction.Admissible`, `Interaction.Solvable`, `Interaction.Isomorphic`, `Interaction.Iso`,
`Interaction.Iso.relabel_mem_endpoints_iff`, `Interaction.item_eq_bind`,
`Interaction.item_eq_some`, `Interaction.literal`, `Interaction.literal_eq_some`,
`Interaction.endpoints`, `Interaction.mem_endpoints`, `Interaction.Linked.left_mem_endpoints`,
`Interaction.Linked.right_mem_endpoints`, `Interaction.mem_unlinked`, `Interaction.reindex`,
`Interaction.reindex_instances`, `Interaction.admissible_reindex_iff`,
`Interaction.solvable_reindex_iff`, `Interaction.literal_reindex`, `Interaction.item_reindex`,
`Interaction.unlinked_reindex`, `Interaction.equations`, `Interaction.equations_reindex`,
`Interaction.resolvent`, `Interaction.resolventWith`, `Interaction.resolventWith_variant`,
`Interaction.unifier_principal`, `Interaction.solvable_iff_unifier`, `Occurrence.relabel`,
`Clause.subst`, `Clause.InstanceOf`, `Clause.Variant`, `Clause.Variant.symm`,
`Clause.Variant.trans`, `Item.subst`, `Item.rename`, `Literal.Complementary`. Package declarations
used: `InstanceIso`, `InstanceIso.ext`, `InstanceIso.reindex`, `InstanceIso.toIso`,
`InstanceIso.toIso_toFun_of_lt`, `InstanceIso.autCard`, `LinksAtInstances`,
`linksAtInstances_of_admissible`, `isomorphic_iff_nonempty_instanceIso`, `interactionWeight`,
`groupoidWeight`, `groupoidWeight_eq_of_isomorphic`, `hiddenWeight`, `interactionDegree`,
`interactionDegree_eq`, `classDegree`, `AtOne.length_instances_reindex`,
`AtOne.principal_mapSymbols`, `AtOne.Equation.mapSymbols`, `AtOne.Term.mapSymbols`, and from
`TranscendentalSyntaxMathlib.Lists.AtOne.Prog.PartnerColouring` `Colour`, `Colour.orig_injective`,
`Colour.IsInner`, `insideHead`, `sideHead`, `complementary_sideHead_iff`, `mapLiteral`, `mapItem`,
`mapItem_subst`, `mapItem_rename`, `mapClause`, `item_mapClause`, `equations_mapClause`,
`solvable_mapClause_iff`, `unlinked_mapClause`, `values_mapLabelledClause`,
`labels_mapLabelledClause`, `IsLiteralAt`, `OuterPositions`, `InsideIndex`, `inside`.
-/

namespace Contraction.PartnerColouring

open TranscendentalSyntax FiniteUnification
open AtOne hiding Programme
open scoped ENNReal

universe u v

/-! ## The colouring at unlinked positions -/

section Colouring

open Classical

variable {S : Type u} {ι : Type v}

/-- Position `k` of instance `n` holds a literal of `c` that no link of `ε` reaches. -/
noncomputable def unlinkedBit {α : Type*} (ε : Interaction α) (c : Clause S) (n k : ℕ) : Bool :=
  decide (IsLiteralAt c k ∧ (⟨n, k⟩ : Occurrence) ∉ ε.endpoints)

/-- The positions of `c` that hold a literal no link of `ε` reaches at instance `n`. -/
noncomputable def unlinkedPositions {α : Type*} (ε : Interaction α) (n : ℕ) (c : Clause S) :
    OuterPositions c :=
  ⟨fun k => unlinkedBit ε c n k, fun _ h => (of_decide_eq_true h).1⟩

variable (X : Programme ι S)

/-- **The colouring at unlinked positions** (E1): each instance coloured outer at the positions
that hold a literal no link reaches, the links kept. -/
noncomputable def colourUnlinked (ε : Interaction ι) : Interaction (InsideIndex X) where
  instances := ε.instances.mapIdx fun n i => ⟨i, unlinkedPositions ε n (X.values i)⟩
  links := ε.links

variable {X}

/-- **Decolouring** (E1): the indices of a coloured interaction along `(i, χ) ↦ i`, the links
kept. -/
def decolourInside (δ : Interaction (InsideIndex X)) : Interaction ι :=
  δ.reindex Sigma.fst

/-- The bit of an occurrence of a coloured interaction. -/
def bitAt (δ : Interaction (InsideIndex X)) (o : Occurrence) : Bool :=
  (δ.instances[o.inst]?.map fun y => y.2.1 o.pos).getD false

/-- The bit of an occurrence is the bit of its instance's index at its position. -/
theorem bitAt_eq {δ : Interaction (InsideIndex X)} {o : Occurrence} {y : InsideIndex X}
    (hy : δ.instances[o.inst]? = some y) : bitAt δ o = y.2.1 o.pos := by
  rw [bitAt, hy]
  rfl

/-- A coloured index is its index with its outer positions. -/
theorem insideIndex_ext {y y' : InsideIndex X} (h : y.1 = y'.1) (h' : ∀ k, y.2.1 k = y'.2.1 k) :
    y = y' := by
  obtain ⟨i, χ⟩ := y
  obtain ⟨i', χ'⟩ := y'
  dsimp only at h h'
  subst h
  have e : χ = χ' := Subtype.ext (funext h')
  subst e
  rfl

/-- The values of `X#` at a coloured index: those of its index, coloured at its bits. -/
theorem values_inside (y : InsideIndex X) :
    (inside X).values y = mapClause (fun k => insideHead (y.2.1 k)) Colour.orig (X.values y.1) :=
  values_mapLabelledClause _ _ _

/-- The labels of `X#` at a coloured index: those of its index, coloured at its bits. -/
theorem labels_inside (y : InsideIndex X) :
    (inside X).labels y = mapClause (fun k => insideHead (y.2.1 k)) Colour.orig (X.labels y.1) :=
  labels_mapLabelledClause _ _ _

/-- The literal of a coloured family at an occurrence: the literal of the family at the index,
with the inside's head at the bit of the occurrence. -/
theorem literal_mapInside {Q : ι → Clause S} {F : InsideIndex X → Clause (Colour S)}
    (hF : ∀ y, F y = mapClause (fun k => insideHead (y.2.1 k)) Colour.orig (Q y.1))
    (δ : Interaction (InsideIndex X)) (o : Occurrence) :
    δ.literal F o =
      (δ.literal (fun y => Q y.1) o).map (mapLiteral (insideHead (bitAt δ o)) Colour.orig) := by
  simp only [Interaction.literal, item_mapClause hF, Interaction.item_eq_bind, bitAt]
  cases δ.instances[o.inst]? with
  | none => rfl
  | some y =>
    dsimp only [Option.bind]
    cases (Q y.1)[o.pos]? with
    | none => rfl
    | some x => cases x <;> rfl

/-- The decolouring has the literals of the coloured interaction over the family of the indices. -/
theorem literal_decolourInside (Q : ι → Clause S) (δ : Interaction (InsideIndex X))
    (o : Occurrence) : (decolourInside δ).literal Q o = δ.literal (fun y => Q y.1) o :=
  Interaction.literal_reindex (fun _ => rfl) δ o

end Colouring

/-! ## Acceptance at the inner colours -/

section Acceptance

open Classical

variable {S : Type u} {ι : Type v} {X : Programme ι S} {P : ι → Clause S}

/-- The symbol of a mapped literal is the symbol of its head. -/
theorem symbol_mapLiteral {S' : Type*} (h : Sign → S → Sign × S') (ψ : S → S') (a : Literal S) :
    (mapLiteral h ψ a).symbol = (h a.sign a.symbol).2 :=
  rfl

/-- The head of the inside is inner exactly at an inner position. -/
theorem isInner_insideHead_iff (b : Bool) (s : Sign) (f : S) :
    (insideHead b s f).2.IsInner ↔ b = false := by
  cases b <;> simp [insideHead, Colour.IsInner]

/-- **Complementarity inside** (S1, S2 on one side): two literals of `X#` are complementary
exactly when the literals are and both positions are inner. -/
theorem complementary_insideHead_iff (b₁ b₂ : Bool) (a₁ a₂ : Literal S) :
    (mapLiteral (insideHead b₁) Colour.orig a₁).Complementary
        (mapLiteral (insideHead b₂) Colour.orig a₂) ↔
      a₁.Complementary a₂ ∧ b₁ = false ∧ b₂ = false := by
  simpa [sideHead] using complementary_sideHead_iff false b₁ false b₂ a₁ a₂

/-- The values of `X#` at a coloured index, over the family `P`. -/
theorem values_inside_eq (hP : ∀ i, X.values i = P i) (y : InsideIndex X) :
    (inside X).values y = mapClause (fun k => insideHead (y.2.1 k)) Colour.orig (P y.1) :=
  (values_inside y).trans (congrArg _ (hP y.1))

/-- **Admissibility at the inner colours** (E2): an interaction over `X#` is admissible on the
inner colours exactly when its decolouring is admissible on all symbols and the ends of its links
are inner. -/
theorem admissible_inside_iff (hP : ∀ i, X.values i = P i) {δ : Interaction (InsideIndex X)} :
    δ.Admissible (inside X).values Colour.IsInner ↔
      (decolourInside δ).Admissible P (fun _ => True) ∧
        ∀ l ∈ δ.links, bitAt δ l.1 = false ∧ bitAt δ l.2 = false := by
  rw [decolourInside,
    Interaction.admissible_reindex_iff (P := fun y : InsideIndex X => P y.1) (fun _ => rfl)]
  have key : ∀ l : Link,
      (∃ a b, δ.literal (inside X).values l.1 = some a ∧
        δ.literal (inside X).values l.2 = some b ∧ a.symbol.IsInner ∧ a.Complementary b) ↔
      (∃ a b, δ.literal (fun y => P y.1) l.1 = some a ∧
        δ.literal (fun y => P y.1) l.2 = some b ∧ True ∧ a.Complementary b) ∧
        bitAt δ l.1 = false ∧ bitAt δ l.2 = false := by
    intro l
    rw [literal_mapInside (values_inside_eq hP), literal_mapInside (values_inside_eq hP)]
    cases δ.literal (fun y => P y.1) l.1 with
    | none => simp
    | some a =>
      cases δ.literal (fun y => P y.1) l.2 with
      | none => simp
      | some b =>
        simp only [Option.map_some, Option.some.injEq, exists_and_left, exists_eq_left',
          symbol_mapLiteral, isInner_insideHead_iff, complementary_insideHead_iff, true_and]
        tauto
  constructor
  · intro h
    exact ⟨⟨h.nonempty, fun l hl => ((key l).1 (h.complementary l hl)).1, h.disjoint,
      h.connected⟩, fun l hl => ((key l).1 (h.complementary l hl)).2⟩
  · rintro ⟨h, hb⟩
    exact ⟨h.nonempty, fun l hl => (key l).2 ⟨h.complementary l hl, hb l hl⟩, h.disjoint,
      h.connected⟩

/-- **Solvability** (E2): an interaction over `X#` is solvable exactly when its decolouring is
solvable over `P`. -/
theorem solvable_inside_iff (hP : ∀ i, X.values i = P i) {δ : Interaction (InsideIndex X)} :
    δ.Solvable (inside X).values ↔ (decolourInside δ).Solvable P := by
  rw [decolourInside,
    Interaction.solvable_reindex_iff (P := fun y : InsideIndex X => P y.1) (fun _ => rfl)]
  exact solvable_mapClause_iff (values_inside_eq hP) Colour.orig_injective δ

/-- At every position of every instance, the bit says whether the position holds a literal that
no link reaches. -/
def UnlinkedRead (δ : Interaction (InsideIndex X)) : Prop :=
  ∀ n y, δ.instances[n]? = some y → ∀ k, y.2.1 k = unlinkedBit δ (X.values y.1) n k

/-- When the bits are read off the links, the ends of the links are inner. -/
theorem bitAt_of_mem_endpoints {δ : Interaction (InsideIndex X)} (hr : UnlinkedRead δ)
    {o : Occurrence} (ho : o ∈ δ.endpoints) : bitAt δ o = false := by
  cases hy : δ.instances[o.inst]? with
  | none => simp [bitAt, hy]
  | some y =>
    rw [bitAt_eq hy, hr o.inst y hy o.pos]
    exact decide_eq_false fun hc => hc.2 ho

/-- **Acceptance at the inner colours** (E2): an interaction over `X#` is accepted on the inner
colours exactly when its decolouring is accepted on all symbols with no completion over `P` and
its bits say which positions hold a literal that no link reaches. -/
theorem accepted_inside_iff (hP : ∀ i, X.values i = P i) {δ : Interaction (InsideIndex X)} :
    (inside X).Accepted Colour.IsInner δ ↔
      (decolourInside δ).Accepted P (fun _ => True) .all ∧ UnlinkedRead δ := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := (admissible_inside_iff hP).1 h.admissible
    refine ⟨⟨ha, (solvable_inside_iff hP).1 h.solvable, fun _ _ _ hr => hr.elim⟩, ?_⟩
    intro n y hy k
    unfold unlinkedBit
    cases hk : y.2.1 k with
    | true =>
      refine (decide_eq_true ⟨y.2.2 k hk, fun hm => ?_⟩).symm
      obtain ⟨l, hl, hlo⟩ := Interaction.mem_endpoints.1 hm
      have hbit : bitAt δ ⟨n, k⟩ = true := (bitAt_eq (o := ⟨n, k⟩) hy).trans hk
      rcases hlo with e | e
      · rw [e, (hb l hl).1] at hbit
        exact Bool.false_ne_true hbit
      · rw [e, (hb l hl).2] at hbit
        exact Bool.false_ne_true hbit
    | false =>
      symm
      apply decide_eq_false
      rintro ⟨⟨a, ha'⟩, hne⟩
      apply hne
      have hv : (decolourInside δ).literal X.values ⟨n, k⟩ = some a := by
        rw [literal_decolourInside]
        exact Interaction.literal_eq_some.mpr (Interaction.item_eq_some.mpr ⟨y, hy, ha'⟩)
      obtain ⟨b, -, hlb, -⟩ := Programme.literal_labels_of_values hv
      rw [literal_decolourInside] at hlb
      have hc : δ.literal (inside X).labels ⟨n, k⟩ =
          some (mapLiteral (insideHead false) Colour.orig b) := by
        rw [literal_mapInside labels_inside, hlb, bitAt_eq (o := ⟨n, k⟩) hy, hk, Option.map_some]
      exact h.complete _ _ hc ⟨(isInner_insideHead_iff false b.sign b.symbol).2 rfl, trivial⟩
  · rintro ⟨h, hr⟩
    refine ⟨(admissible_inside_iff hP).2 ⟨h.admissible, fun l hl => ?_⟩,
      (solvable_inside_iff hP).2 h.solvable, ?_⟩
    · exact ⟨bitAt_of_mem_endpoints hr (Interaction.Linked.left_mem_endpoints (Or.inl hl)),
        bitAt_of_mem_endpoints hr (Interaction.Linked.right_mem_endpoints (Or.inl hl))⟩
    · intro o a ha hreq
      rw [literal_mapInside labels_inside] at ha
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
      have hbit : bitAt δ o = false := (isInner_insideHead_iff _ _ _).1 hreq.1
      by_contra hne
      rw [← literal_decolourInside] at hb
      obtain ⟨σ, hv⟩ := Programme.literal_values_of_labels hb
      rw [literal_decolourInside] at hv
      obtain ⟨y, hy, hk⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp hv)
      rw [bitAt_eq hy, hr o.inst y hy o.pos] at hbit
      exact of_decide_eq_false hbit ⟨⟨_, hk⟩, hne⟩

end Acceptance

/-! ## The inverse -/

section Inverse

variable {S : Type u} {ι : Type v} {X : Programme ι S} {P : ι → Clause S}

/-- The coloured index of instance `n`. -/
theorem getElem?_colourUnlinked (ε : Interaction ι) (n : ℕ) :
    (colourUnlinked X ε).instances[n]? =
      ε.instances[n]?.map fun i => ⟨i, unlinkedPositions ε n (X.values i)⟩ := by
  simp only [colourUnlinked, List.getElem?_mapIdx]

/-- **Decolouring undoes the colouring** (E3). -/
theorem decolourInside_colourUnlinked (ε : Interaction ι) :
    decolourInside (colourUnlinked X ε) = ε := by
  have h : (ε.instances.mapIdx fun n i =>
      (⟨i, unlinkedPositions ε n (X.values i)⟩ : InsideIndex X)).map Sigma.fst = ε.instances := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_map, List.getElem?_mapIdx]
    cases ε.instances[n]? <;> rfl
  show Interaction.mk ((ε.instances.mapIdx fun n i =>
      (⟨i, unlinkedPositions ε n (X.values i)⟩ : InsideIndex X)).map Sigma.fst) ε.links = ε
  rw [h]

/-- The bits of the colouring are read off the links. -/
theorem unlinkedRead_colourUnlinked (ε : Interaction ι) : UnlinkedRead (colourUnlinked X ε) := by
  intro n y hy k
  rw [getElem?_colourUnlinked] at hy
  obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hy
  rfl

/-- **The colouring of an object is accepted** on the inner colours (E3). -/
theorem accepted_colourUnlinked (hP : ∀ i, X.values i = P i) {ε : Interaction ι}
    (h : ε.Accepted P (fun _ => True) .all) :
    (inside X).Accepted Colour.IsInner (colourUnlinked X ε) :=
  (accepted_inside_iff hP).2
    ⟨by rw [decolourInside_colourUnlinked]; exact h, unlinkedRead_colourUnlinked ε⟩

/-- **The colouring undoes decolouring on accepted pieces** (E3, S6): an accepted piece is the
colouring of its decolouring, so forgetting the colours is injective on accepted pieces. -/
theorem colourUnlinked_decolourInside (hP : ∀ i, X.values i = P i)
    {δ : Interaction (InsideIndex X)} (h : (inside X).Accepted Colour.IsInner δ) :
    colourUnlinked X (decolourInside δ) = δ := by
  have hr := ((accepted_inside_iff hP).1 h).2
  have hi : (decolourInside δ).instances.mapIdx (fun n i =>
      (⟨i, unlinkedPositions (decolourInside δ) n (X.values i)⟩ : InsideIndex X)) =
      δ.instances := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_mapIdx]
    cases hy : δ.instances[n]? with
    | none => simp [decolourInside, hy]
    | some y =>
      have hn : (decolourInside δ).instances[n]? = some y.1 := by simp [decolourInside, hy]
      rw [hn, Option.map_some]
      congr 1
      exact insideIndex_ext rfl fun k => (hr n y hy k).symm
  show Interaction.mk ((decolourInside δ).instances.mapIdx (fun n i =>
      (⟨i, unlinkedPositions (decolourInside δ) n (X.values i)⟩ : InsideIndex X))) δ.links = δ
  rw [hi]

end Inverse

/-! ## Isomorphisms -/

section Isomorphisms

/-- An isomorphism on the instances keeps the linked positions, when links join instances. -/
theorem mem_endpoints_iso {α : Type*} {ε ε' : Interaction α} (f : InstanceIso ε ε')
    (hε : LinksAtInstances ε) (hε' : LinksAtInstances ε') (n : Fin ε.instances.length) (k : ℕ) :
    (⟨f.toEquiv n, k⟩ : Occurrence) ∈ ε'.endpoints ↔ (⟨n, k⟩ : Occurrence) ∈ ε.endpoints := by
  have h := (f.toIso hε hε').relabel_mem_endpoints_iff (o := ⟨n, k⟩) n.2
  simpa only [Occurrence.relabel, InstanceIso.toIso_toFun_of_lt f hε hε' n.2] using h

variable {S : Type u} {ι : Type v} {X : Programme ι S} {P : ι → Clause S}

/-- The bits read off the links are kept by isomorphisms on the instances. -/
theorem unlinkedBit_iso {α : Type*} {ε ε' : Interaction α} (f : InstanceIso ε ε')
    (hε : LinksAtInstances ε) (hε' : LinksAtInstances ε') (c : Clause S)
    (n : Fin ε.instances.length) (k : ℕ) :
    unlinkedBit ε' c (f.toEquiv n) k = unlinkedBit ε c n k :=
  decide_eq_decide.2 (and_congr_right fun _ => not_congr (mem_endpoints_iso f hε hε' n k))

/-- Decolouring keeps the number of instances. -/
theorem length_decolourInside (δ : Interaction (InsideIndex X)) :
    (decolourInside δ).instances.length = δ.instances.length :=
  length_instances_reindex _ δ

/-- An isomorphism on the instances of the decolourings of two accepted pieces keeps their
coloured indices. -/
theorem getElem?_isoInside (hP : ∀ i, X.values i = P i) {δ δ' : Interaction (InsideIndex X)}
    (h : (inside X).Accepted Colour.IsInner δ) (h' : (inside X).Accepted Colour.IsInner δ')
    (g : InstanceIso (decolourInside δ) (decolourInside δ'))
    (n : Fin (decolourInside δ).instances.length) :
    δ'.instances[(g.toEquiv n : ℕ)]? = δ.instances[(n : ℕ)]? := by
  obtain ⟨hε, hr⟩ := (accepted_inside_iff hP).1 h
  obtain ⟨hε', hr'⟩ := (accepted_inside_iff hP).1 h'
  have hn : (n : ℕ) < δ.instances.length := length_decolourInside δ ▸ n.2
  have hgn : (g.toEquiv n : ℕ) < δ'.instances.length :=
    length_decolourInside δ' ▸ (g.toEquiv n).2
  rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hgn]
  congr 1
  have hi : δ'.instances[(g.toEquiv n : ℕ)].1 = δ.instances[(n : ℕ)].1 := by
    have h1 := g.index_eq n
    simp only [Fin.getElem_fin] at h1
    simpa [decolourInside] using h1
  refine insideIndex_ext hi fun k => ?_
  rw [hr' _ _ (List.getElem?_eq_getElem hgn) k, hr _ _ (List.getElem?_eq_getElem hn) k, hi]
  exact unlinkedBit_iso g (linksAtInstances_of_admissible hε.admissible)
    (linksAtInstances_of_admissible hε'.admissible) _ n k

/-- **Isomorphisms lift along decolouring** (E4): between accepted pieces, an isomorphism on the
instances of the decolourings is one of the pieces. -/
def liftIsoInside (hP : ∀ i, X.values i = P i) {δ δ' : Interaction (InsideIndex X)}
    (h : (inside X).Accepted Colour.IsInner δ) (h' : (inside X).Accepted Colour.IsInner δ')
    (g : InstanceIso (decolourInside δ) (decolourInside δ')) : InstanceIso δ δ' where
  toEquiv := (finCongr (length_decolourInside δ).symm).trans
    (g.toEquiv.trans (finCongr (length_decolourInside δ')))
  index_eq n := by
    have h1 := getElem?_isoInside hP h h' g (Fin.cast (length_decolourInside δ).symm n)
    simp only [Fin.val_cast] at h1
    simp only [Fin.getElem_fin, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    exact h1
  linked_iff n m p q := g.linked_iff (Fin.cast (length_decolourInside δ).symm n)
    (Fin.cast (length_decolourInside δ).symm m) p q

/-- The automorphisms of an accepted piece are those of its decolouring. -/
def autEquivInside (hP : ∀ i, X.values i = P i) {δ : Interaction (InsideIndex X)}
    (h : (inside X).Accepted Colour.IsInner δ) :
    InstanceIso δ δ ≃ InstanceIso (decolourInside δ) (decolourInside δ) where
  toFun := InstanceIso.reindex Sigma.fst
  invFun := liftIsoInside hP h h
  left_inv _ := InstanceIso.ext (Equiv.ext fun _ => Fin.ext rfl)
  right_inv _ := InstanceIso.ext (Equiv.ext fun _ => Fin.ext rfl)

/-- **Equal automorphism groups** (E4). -/
theorem autCard_decolourInside (hP : ∀ i, X.values i = P i) {δ : Interaction (InsideIndex X)}
    (h : (inside X).Accepted Colour.IsInner δ) :
    InstanceIso.autCard (decolourInside δ) = InstanceIso.autCard δ :=
  (Nat.card_congr (autEquivInside hP h)).symm

/-- **Isomorphisms** (E4): two accepted pieces are isomorphic exactly when their decolourings
are. -/
theorem isomorphic_decolourInside_iff (hP : ∀ i, X.values i = P i)
    {δ δ' : Interaction (InsideIndex X)} (h : (inside X).Accepted Colour.IsInner δ)
    (h' : (inside X).Accepted Colour.IsInner δ') :
    Interaction.Isomorphic (decolourInside δ) (decolourInside δ') ↔
      Interaction.Isomorphic δ δ' := by
  obtain ⟨hε, -⟩ := (accepted_inside_iff hP).1 h
  obtain ⟨hε', -⟩ := (accepted_inside_iff hP).1 h'
  rw [isomorphic_iff_nonempty_instanceIso (linksAtInstances_of_admissible hε.admissible)
      (linksAtInstances_of_admissible hε'.admissible),
    isomorphic_iff_nonempty_instanceIso (linksAtInstances_of_admissible h.admissible)
      (linksAtInstances_of_admissible h'.admissible)]
  exact ⟨fun ⟨g⟩ => ⟨liftIsoInside hP h h' g⟩, fun ⟨f⟩ => ⟨InstanceIso.reindex Sigma.fst f⟩⟩

end Isomorphisms

/-! ## The classes, their weights and degrees -/

section Classes

variable {S : Type u} {ι : Type v} {X : Programme ι S} {P : ι → Clause S}

variable (X) in
/-- The accepted pieces and the objects, by decolouring (E3). -/
noncomputable def acceptedEquivInside (hP : ∀ i, X.values i = P i) :
    {δ // (inside X).Accepted Colour.IsInner δ} ≃
      {ε : Interaction ι // ε.Accepted P (fun _ => True) .all} where
  toFun δ := ⟨decolourInside δ.1, ((accepted_inside_iff hP).1 δ.2).1⟩
  invFun ε := ⟨colourUnlinked X ε.1, accepted_colourUnlinked hP ε.2⟩
  left_inv δ := Subtype.ext (colourUnlinked_decolourInside hP δ.2)
  right_inv ε := Subtype.ext (decolourInside_colourUnlinked ε.1)

variable (X) in
/-- **The pieces are the objects** (E5): the classes of `X#` accepted on the inner colours and
the classes of the interactions over `P` accepted on all symbols with no completion, by
decolouring. -/
noncomputable def innerClassEquiv (hP : ∀ i, X.values i = P i) :
    ProgrammeExecution (inside X) Colour.IsInner ≃ Execution P (fun _ => True) .all :=
  Quotient.congr (acceptedEquivInside X hP) fun δ δ' =>
    (isomorphic_decolourInside_iff hP δ.2 δ'.2).symm

/-- The class of an accepted piece goes to the class of its decolouring. -/
theorem innerClassEquiv_mk (hP : ∀ i, X.values i = P i) (δ : Interaction (InsideIndex X))
    (h : (inside X).Accepted Colour.IsInner δ) :
    innerClassEquiv X hP (ProgrammeExecution.mk _ _ δ h) =
      Execution.mk _ _ _ (decolourInside δ) ((accepted_inside_iff hP).1 h).1 :=
  rfl

/-- A piece goes to the class of the decolouring of its representative. -/
theorem innerClassEquiv_eq (hP : ∀ i, X.values i = P i)
    (c : ProgrammeExecution (inside X) Colour.IsInner) :
    innerClassEquiv X hP c =
      Execution.mk _ _ _ (decolourInside (ProgrammeExecution.rep _ _ c))
        ((accepted_inside_iff hP).1 (ProgrammeExecution.rep_accepted _ _ c)).1 :=
  (congrArg (innerClassEquiv X hP) (ProgrammeExecution.mk_rep _ _ c).symm).trans
    (innerClassEquiv_mk hP _ _)

/-- The decolouring of the representative of a piece is isomorphic to the representative of its
object. -/
theorem isomorphic_rep_innerClassEquiv (hP : ∀ i, X.values i = P i)
    (c : ProgrammeExecution (inside X) Colour.IsInner) :
    Interaction.Isomorphic (decolourInside (ProgrammeExecution.rep _ _ c))
      (Execution.rep _ _ _ (innerClassEquiv X hP c)) := by
  rw [innerClassEquiv_eq hP c]
  exact Execution.isomorphic_rep _ _ _ _ _

/-- With each coloured index weighted as its index, decolouring keeps the interaction weight. -/
theorem interactionWeight_decolourInside (w : ι → ℝ≥0∞) (δ : Interaction (InsideIndex X)) :
    interactionWeight (fun y => w y.1) δ = interactionWeight w (decolourInside δ) := by
  simp only [interactionWeight, decolourInside, Interaction.reindex_instances, List.map_map,
    Function.comp_def]

/-- With each coloured index of the degree of its index, decolouring keeps the degree. -/
theorem interactionDegree_decolourInside (deg : ι → ℕ) (δ : Interaction (InsideIndex X)) :
    interactionDegree (fun y => deg y.1) δ = interactionDegree deg (decolourInside δ) := by
  simp only [interactionDegree, decolourInside, Interaction.reindex_instances, List.map_map,
    Function.comp_def]

/-- With each coloured index weighted as its index, decolouring keeps the groupoid weight of an
accepted piece. -/
theorem groupoidWeight_decolourInside (hP : ∀ i, X.values i = P i) (w : ι → ℝ≥0∞)
    {δ : Interaction (InsideIndex X)} (h : (inside X).Accepted Colour.IsInner δ) :
    groupoidWeight (fun y => w y.1) δ = groupoidWeight w (decolourInside δ) := by
  rw [groupoidWeight, groupoidWeight, interactionWeight_decolourInside,
    autCard_decolourInside hP h]

/-- **Weights** (E6): with each coloured index weighted as its index, a piece has the groupoid
weight of its object. -/
theorem hiddenWeight_innerClassEquiv (hP : ∀ i, X.values i = P i) (w : ι → ℝ≥0∞)
    (c : ProgrammeExecution (inside X) Colour.IsInner) :
    hiddenWeight (inside X) (fun y => w y.1) Colour.IsInner c =
      groupoidWeight w (Execution.rep _ _ _ (innerClassEquiv X hP c)) := by
  have hc := ProgrammeExecution.rep_accepted _ _ c
  show groupoidWeight (fun y => w y.1) (ProgrammeExecution.rep _ _ c) = _
  rw [groupoidWeight_decolourInside hP w hc]
  exact (groupoidWeight_eq_of_isomorphic
    (linksAtInstances_of_admissible ((accepted_inside_iff hP).1 hc).1.admissible)
    (linksAtInstances_of_admissible (Execution.rep_accepted _ _ _ _).admissible)
    (isomorphic_rep_innerClassEquiv hP c)).symm

/-- **Degrees** (E6): with each coloured index of the degree of its index, a piece has the degree
of its object. -/
theorem classDegree_innerClassEquiv (hP : ∀ i, X.values i = P i) (deg : ι → ℕ)
    (c : ProgrammeExecution (inside X) Colour.IsInner) :
    classDegree (inside X) Colour.IsInner (fun y => deg y.1) c =
      interactionDegree deg (Execution.rep _ _ _ (innerClassEquiv X hP c)) := by
  have hε := ((accepted_inside_iff hP).1 (ProgrammeExecution.rep_accepted _ _ c)).1
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible hε.admissible)
    (linksAtInstances_of_admissible (Execution.rep_accepted _ _ _ _).admissible)).1
    (isomorphic_rep_innerClassEquiv hP c)
  rw [classDegree, interactionDegree_decolourInside]
  exact (interactionDegree_eq f).symm

end Classes

/-! ## Residuals -/

section Residuals

variable {S : Type u} {ι : Type v} {X : Programme ι S} {P : ι → Clause S}

/-- A list with every literal coloured outer (E7): `f^s(t)` becomes `(outer f s)⁺(orig t)`, the
symbols inside terms along `orig`. -/
def outerClause (c : Clause S) : Clause (Colour S) :=
  c.map (mapItem (insideHead true) Colour.orig)

/-- An instance of a list stays one when both are coloured outer. -/
theorem instanceOf_outerClause {c c' : Clause S} (h : Clause.InstanceOf c c') :
    Clause.InstanceOf (outerClause c) (outerClause c') := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨fun y => Term.mapSymbols Colour.orig (ρ y), ?_⟩
  have e : (outerClause c).subst (fun y => Term.mapSymbols Colour.orig (ρ y)) =
      outerClause (c.subst ρ) := by
    simp only [outerClause, Clause.subst, List.map_map, Function.comp_def, mapItem_subst]
  rw [e]
  exact hρ.map _

/-- **Variants are kept when every literal is coloured outer** (E7). -/
theorem variant_outerClause {c c' : Clause S} (h : Clause.Variant c c') :
    Clause.Variant (outerClause c) (outerClause c') :=
  ⟨instanceOf_outerClause h.1, instanceOf_outerClause h.2⟩

open Classical in
/-- The resolvent of an accepted piece, with a substitution read over the colours, is the
resolvent of its decolouring with every literal coloured outer: its unlinked positions are outer,
and the colouring of a term does not see the heads. -/
theorem resolventWith_inside (hP : ∀ i, X.values i = P i) {δ : Interaction (InsideIndex X)}
    (h : (inside X).Accepted Colour.IsInner δ) (μ : ℕ → Term S) :
    δ.resolventWith (inside X).values (fun v => Term.mapSymbols Colour.orig (μ v)) =
      outerClause ((decolourInside δ).resolventWith P μ) := by
  have hr := ((accepted_inside_iff hP).1 h).2
  unfold Interaction.resolventWith outerClause
  rw [unlinked_mapClause (values_inside_eq hP), decolourInside,
    Interaction.unlinked_reindex (P := fun y : InsideIndex X => P y.1) (fun _ => rfl),
    List.map_filterMap]
  refine List.filterMap_congr rfl fun o ho => ?_
  have hne : o ∉ δ.endpoints := (Interaction.mem_unlinked.mp ho).2
  rw [item_mapClause (values_inside_eq hP),
    Interaction.item_reindex (P := fun y : InsideIndex X => P y.1) (fun _ => rfl),
    Interaction.item_eq_bind]
  cases hy : δ.instances[o.inst]? with
  | none => rfl
  | some y =>
    dsimp only [Option.bind]
    cases hx : (P y.1)[o.pos]? with
    | none => rfl
    | some x =>
      have e : mapItem (insideHead (y.2.1 o.pos)) Colour.orig x =
          mapItem (insideHead true) Colour.orig x := by
        cases x with
        | term t => rfl
        | literal a =>
          have hb : y.2.1 o.pos = true := by
            rw [hr o.inst y hy o.pos]
            exact decide_eq_true ⟨⟨a, by rw [hP]; exact hx⟩, hne⟩
          rw [hb]
      simp only [Option.map_some, e, mapItem_subst, mapItem_rename]

/-- The values of the hiding of `X#` at a piece are the resolvent of its representative. -/
theorem values_hide_inside [DecidableEq S] (c : ProgrammeExecution (inside X) Colour.IsInner) :
    ((inside X).hide Colour.IsInner).values c =
      (ProgrammeExecution.rep _ _ c).resolvent (inside X).values :=
  ProgrammeExecution.residual_values _ _ c

/-- The resolvent of an accepted piece is a variant of the resolvent of its decolouring, with
every literal coloured outer. Their principal unifiers differ by `orig`. -/
theorem resolvent_inside_variant [DecidableEq S] (hP : ∀ i, X.values i = P i)
    {δ : Interaction (InsideIndex X)} (h : (inside X).Accepted Colour.IsInner δ) :
    Clause.Variant (δ.resolvent (inside X).values)
      (outerClause ((decolourInside δ).resolvent P)) := by
  obtain ⟨hε, -⟩ := (accepted_inside_iff hP).1 h
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.mp hε.solvable
  obtain ⟨μ', hμ'⟩ := Interaction.solvable_iff_unifier.mp h.solvable
  have hp := principal_mapSymbols Colour.orig_injective (Interaction.unifier_principal hμ)
  have heq : δ.equations (inside X).values =
      ((decolourInside δ).equations P).map (Equation.mapSymbols Colour.orig) := by
    rw [equations_mapClause (values_inside_eq hP), decolourInside,
      Interaction.equations_reindex (P := fun y : InsideIndex X => P y.1) (fun _ => rfl)]
  rw [← heq] at hp
  have h₁ := Interaction.resolventWith_variant (Interaction.unifier_principal hμ') hp
  rw [resolventWith_inside hP h μ] at h₁
  rw [Interaction.resolvent, hμ', Option.getD_some, Interaction.resolvent, hμ, Option.getD_some]
  exact h₁

/-- **Residuals** (E7): the values of the hiding of `X#` at a piece are a variant of the resolvent
of its object, with every literal coloured outer. -/
theorem values_hide_variant_outerClause [DecidableEq S] (hP : ∀ i, X.values i = P i)
    (c : ProgrammeExecution (inside X) Colour.IsInner) :
    Clause.Variant (((inside X).hide Colour.IsInner).values c)
      (outerClause (Execution.resolvent _ _ _ (innerClassEquiv X hP c))) := by
  have hv : Clause.Variant ((decolourInside (ProgrammeExecution.rep _ _ c)).resolvent P)
      (Execution.resolvent _ _ _ (innerClassEquiv X hP c)) := by
    rw [innerClassEquiv_eq hP c]
    exact (Execution.resolvent_mk_variant _).symm
  rw [values_hide_inside]
  exact (resolvent_inside_variant hP (ProgrammeExecution.rep_accepted _ _ c)).trans
    (variant_outerClause hv)

end Residuals

end Contraction.PartnerColouring
