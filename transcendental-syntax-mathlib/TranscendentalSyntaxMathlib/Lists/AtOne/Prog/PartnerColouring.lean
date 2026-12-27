import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Symbols

/-!
# The colouring by partners

Paper I (Structure) at main 53df42cb, Theorem 6.20 (STR-120), *Full abstraction for weights*: a
step towards the first part of its proof, *The weights through patterns*. Let `W` be a context
and `X` an inside, programmes whose groups are trivial, with every literal of `X` required, so
that the union `W + X` requires every literal. In an interaction over `W + X` accepted on all
symbols every literal is linked, and its partner lies on the same side or on the other one.
Colouring each literal by that side makes the interaction one over a coloured union `W# + X#`,
in which the literals of `X` linked inside `X` carry the inner colours and the context `W#`
requires none of them, so that staging at the inner colours applies to the coloured union. This
module defines the coloured programmes and proves that colouring and decolouring are inverse
bijections of the accepted interactions;
`TranscendentalSyntaxMathlib.Lists.AtOne.Prog.PartnerColouringClasses` compares their classes,
weights, degrees, residuals and graded weighted executions. The items are labelled as in the
plan of the proof: M for the maps, S for the side conditions, K for what the colouring keeps.

* **Heads that vary by position** (`mapLiteral`, `mapItem`, `mapLabelled`, `mapClause`,
  `mapLabelledClause`): a map of the heads of literals, sign and symbol, chosen position by
  position, with a map `ψ` of the symbols inside arguments. It commutes with substitution
  (`mapItem_subst`, `mapLabelled_instantiate`), so a value stays an instance of its label.
* **Interactions over two families with the same arguments** (`equations_mapClause`,
  `solvable_mapClause_iff`, `unlinked_mapClause`): over a family and its image along such maps,
  an interaction has the same occurrences and unlinked occurrences and the images of its
  equations along `ψ`; for `ψ` injective it is solvable over one exactly when over the other
  (S4). The package's `AtOne.Interaction.solvable_mapSymbols_iff` is the case of one map of the
  symbols of all heads, signs kept; the proof is the same, through `AtOne.solves_mapSymbols` and
  `AtOne.solves_pull`.
* **Colours** (M1; `Colour`, `Colour.decolour`, `Colour.orig_injective`): `inner f`, `outer f s`
  with `s` the sign of the inside's literal, and `orig f`; the symbols inside terms go along the
  injective `orig`.
* **Complementarity on each colour** (S1, S2; `complementary_sideHead_iff`): the outer literals
  of `X#` have the sign `+` and those of `W#` the sign `-`, inner heads occur only in `X#` and
  orig heads only in `W#`. So two coloured literals are complementary exactly when the literals
  are complementary and the positions read the sides: both outer when the literals lie on
  different sides, neither when they lie on the same side.
* **The coloured programmes** (M2, M3; `inside`, `context`): an index of `X#` or of `W#` is an
  index with a choice of outer positions among the literal positions of its list
  (`OuterPositions`), at which its labelled list is coloured position by position, values and
  labels alike. `X#` requires every literal, and `W#` every literal whose colour is not inner, so
  `W#` avoids the inner colours (`context_avoids`).
* **Decolouring** (M4; `decolourIndex`, `decolour`): a coloured interaction reindexed along
  `(j, χ) ↦ j` and `(i, χ) ↦ i`, the links kept.
* **Acceptance** (K1, S3, S5; `admissible_union_iff`, `solvable_union_iff`, `complete_union_iff`,
  `accepted_union_iff`): a coloured interaction is accepted on all symbols over `W# + X#` exactly
  when its decolouring is accepted on all symbols over `W + X` and the colours at the two ends of
  each link read whether the link crosses (`LinksRead`). Nonemptiness, disjointness and
  connectedness are those of the decolouring, as the links are the same; on both sides
  completeness links every literal occurrence.
* **The colouring by partners** (M5, K1; `outerBit`, `colour`, `accepted_colour`,
  `decolour_colour`, `colour_decolour`): a position of an instance is outer when it holds a
  literal whose partner lies on the other side. The colouring of an accepted interaction is
  accepted, decolouring undoes colouring, and on accepted coloured interactions colouring undoes
  decolouring.

Two points of the plan are proved here.
* M5's colouring is total on the literal positions of an accepted interaction: completeness on
  all symbols, with every literal required, links every literal occurrence, so at each literal
  position the bit reads the side of its partner (`outerBit_decolour`, through
  `Interaction.exists_linked_of_mem_endpoints`). At the ends of each link, `outerBit_of_linked`
  reads the bit, for `linksRead_colour`.
* S6: the outer positions are chosen among the literal positions only, so a coloured index is
  its index with its bits at those positions (`eq_of_decolourIndex_eq`), and forgetting the
  colours is injective on accepted coloured interactions (`colour_decolour`). Coloured indices
  that no accepted interaction uses play no part.

Core declarations used: `Programme.union`, `Programme.values`, `Programme.labels`,
`Programme.Avoids`, `Programme.Accepted`, `Programme.Complete`,
`Programme.literal_labels_of_values`, `LabelledItem.ext`, `LabelledItem.instantiate`,
`LabelledClause.values`, `LabelledClause.labels`, `Interaction.item`, `Interaction.literal`,
`Interaction.argument`, `Interaction.equations`, `Interaction.occurrences`, `Interaction.unlinked`,
`Interaction.endpoints`, `Interaction.Linked`, `Interaction.Admissible`, `Interaction.Solvable`,
`Interaction.reindex`, `Interaction.reindex_instances`, `Interaction.admissible_reindex_iff`,
`Interaction.solvable_reindex_iff`, `Interaction.literal_reindex`, `Interaction.item_eq_bind`,
`Interaction.item_eq_some`, `Interaction.literal_eq_some`, `Interaction.Linked.eq_of_linked`,
`Interaction.exists_linked_of_mem_endpoints`, `Item.subst`, `Item.rename`, `Item.literal?`,
`Literal.subst`, `Literal.Complementary`, `Term.subst`, `Term.rename`, `Sign.flip`. Package
declarations used, from `TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Symbols`:
`AtOne.Term.mapSymbols`, `AtOne.Term.mapSymbols_subst`, `AtOne.Term.mapSymbols_rename`,
`AtOne.Term.pull`, `AtOne.Term.pull_subst_mapSymbols`, `AtOne.Equation.mapSymbols`,
`AtOne.solves_mapSymbols`, `AtOne.solves_pull`.
-/

namespace Contraction.PartnerColouring

open TranscendentalSyntax FiniteUnification
open AtOne hiding Programme
open scoped ENNReal

universe u v w

/-! ## Heads that vary by position -/

section Heads

variable {S : Type u} {S' : Type v}

/-- The image of a literal along a map `h` of its head, its sign and its symbol, and a map `ψ`
of the symbols inside its argument. -/
def mapLiteral (h : Sign → S → Sign × S') (ψ : S → S') (a : Literal S) : Literal S' :=
  ⟨(h a.sign a.symbol).1, (h a.sign a.symbol).2, Term.mapSymbols ψ a.arg⟩

/-- The image of an item: the head of a literal along `h`, the symbols inside terms along `ψ`. -/
def mapItem (h : Sign → S → Sign × S') (ψ : S → S') : Item S → Item S'
  | .term t => .term (Term.mapSymbols ψ t)
  | .literal a => .literal (mapLiteral h ψ a)

/-- Mapping a literal commutes with substitution, the substitution mapped along `ψ`. -/
theorem mapLiteral_subst (h : Sign → S → Sign × S') (ψ : S → S') (ρ : ℕ → Term S)
    (a : Literal S) :
    mapLiteral h ψ (a.subst ρ) = (mapLiteral h ψ a).subst fun y => Term.mapSymbols ψ (ρ y) := by
  simp [mapLiteral, Literal.subst, Term.mapSymbols_subst]

/-- Mapping an item commutes with substitution, the substitution mapped along `ψ`. -/
theorem mapItem_subst (h : Sign → S → Sign × S') (ψ : S → S') (ρ : ℕ → Term S) (x : Item S) :
    mapItem h ψ (x.subst ρ) = (mapItem h ψ x).subst fun y => Term.mapSymbols ψ (ρ y) := by
  cases x with
  | term t => simp [mapItem, Item.subst, Term.mapSymbols_subst]
  | literal a => simp [mapItem, Item.subst, mapLiteral_subst]

/-- Mapping an item commutes with renaming its variables. -/
theorem mapItem_rename (h : Sign → S → Sign × S') (ψ : S → S') (g : ℕ → ℕ) (x : Item S) :
    mapItem h ψ (x.rename g) = (mapItem h ψ x).rename g := by
  rw [Item.rename, mapItem_subst, Item.rename]
  rfl

/-- The literal of a mapped item is the mapped literal of the item. -/
theorem literal?_mapItem (h : Sign → S → Sign × S') (ψ : S → S') (x : Item S) :
    (mapItem h ψ x).literal? = x.literal?.map (mapLiteral h ψ) := by
  cases x <;> rfl

/-- On terms, the map of heads plays no part. -/
theorem mapItem_term (h h' : Sign → S → Sign × S') (ψ : S → S') (t : Term S) :
    mapItem h ψ (.term t) = mapItem h' ψ (.term t) :=
  rfl

/-- The image of a labelled item: its value and its label, with the same maps. The value stays an
instance of the label, since the maps commute with substitution. -/
def mapLabelled (h : Sign → S → Sign × S') (ψ : S → S') (l : LabelledItem S) :
    LabelledItem S' where
  value := mapItem h ψ l.value
  label := mapItem h ψ l.label
  isInstance := by
    obtain ⟨σ, hσ⟩ := l.isInstance
    exact ⟨fun y => Term.mapSymbols ψ (σ y), by rw [← mapItem_subst, hσ]⟩

/-- The value of a mapped labelled item is the mapped value. -/
@[simp] theorem mapLabelled_value (h : Sign → S → Sign × S') (ψ : S → S') (l : LabelledItem S) :
    (mapLabelled h ψ l).value = mapItem h ψ l.value := rfl

/-- The label of a mapped labelled item is the mapped label. -/
@[simp] theorem mapLabelled_label (h : Sign → S → Sign × S') (ψ : S → S') (l : LabelledItem S) :
    (mapLabelled h ψ l).label = mapItem h ψ l.label := rfl

/-- Mapping a labelled item commutes with instantiation, the substitution mapped along `ψ`. -/
theorem mapLabelled_instantiate (h : Sign → S → Sign × S') (ψ : S → S') (ρ : ℕ → Term S)
    (l : LabelledItem S) :
    mapLabelled h ψ (l.instantiate ρ) =
      (mapLabelled h ψ l).instantiate fun y => Term.mapSymbols ψ (ρ y) :=
  LabelledItem.ext (mapItem_subst h ψ ρ l.value) rfl

/-- The image of a list, with the map of heads chosen position by position. -/
def mapClause (hd : ℕ → Sign → S → Sign × S') (ψ : S → S') (c : Clause S) : Clause S' :=
  c.mapIdx fun k x => mapItem (hd k) ψ x

/-- The image of a labelled list, with the map of heads chosen position by position. -/
def mapLabelledClause (hd : ℕ → Sign → S → Sign × S') (ψ : S → S') (c : LabelledClause S) :
    LabelledClause S' :=
  c.mapIdx fun k l => mapLabelled (hd k) ψ l

/-- Position `k` of a mapped list holds the item at `k` mapped with the head map of `k`. -/
theorem getElem?_mapClause (hd : ℕ → Sign → S → Sign × S') (ψ : S → S') (c : Clause S)
    (k : ℕ) : (mapClause hd ψ c)[k]? = c[k]?.map (mapItem (hd k) ψ) := by
  simp [mapClause]

/-- The values of a mapped labelled list are the mapped values. -/
theorem values_mapLabelledClause (hd : ℕ → Sign → S → Sign × S') (ψ : S → S')
    (c : LabelledClause S) :
    (mapLabelledClause hd ψ c).values = mapClause hd ψ c.values := by
  apply List.ext_getElem?
  intro k
  simp [mapLabelledClause, mapClause, LabelledClause.values, Option.map_map, Function.comp_def]

/-- The labels of a mapped labelled list are the mapped labels. -/
theorem labels_mapLabelledClause (hd : ℕ → Sign → S → Sign × S') (ψ : S → S')
    (c : LabelledClause S) :
    (mapLabelledClause hd ψ c).labels = mapClause hd ψ c.labels := by
  apply List.ext_getElem?
  intro k
  simp [mapLabelledClause, mapClause, LabelledClause.labels, Option.map_map, Function.comp_def]

end Heads

/-! ## Interactions over two families with the same arguments -/

section Families

variable {S : Type u} {S' : Type v} {ι : Type w} {P : ι → Clause S} {P' : ι → Clause S'}
  {hd : ι → ℕ → Sign → S → Sign × S'} {ψ : S → S'}

/-- Over the mapped family, the item at an occurrence is its item mapped at its position. -/
theorem item_mapClause (hP : ∀ i, P' i = mapClause (hd i) ψ (P i)) (δ : Interaction ι)
    (o : Occurrence) :
    δ.item P' o =
      δ.instances[o.inst]?.bind fun i => (P i)[o.pos]?.map (mapItem (hd i o.pos) ψ) := by
  rw [Interaction.item_eq_bind]
  congr 1
  funext i
  rw [hP, getElem?_mapClause]

/-- An occurrence holds a literal over the mapped family exactly when it does over the family. -/
theorem literal_isSome_mapClause (hP : ∀ i, P' i = mapClause (hd i) ψ (P i))
    (δ : Interaction ι) (o : Occurrence) :
    (δ.literal P' o).isSome = (δ.literal P o).isSome := by
  simp only [Interaction.literal, item_mapClause hP, Interaction.item_eq_bind]
  cases δ.instances[o.inst]? with
  | none => rfl
  | some i =>
    dsimp only [Option.bind]
    cases (P i)[o.pos]? with
    | none => rfl
    | some x => cases x <;> rfl

/-- The argument at an occurrence over the mapped family is its argument mapped along `ψ`. -/
theorem argument_mapClause (hP : ∀ i, P' i = mapClause (hd i) ψ (P i)) (δ : Interaction ι)
    (o : Occurrence) : δ.argument P' o = (δ.argument P o).map (Term.mapSymbols ψ) := by
  simp only [Interaction.argument, Interaction.literal, item_mapClause hP,
    Interaction.item_eq_bind]
  cases δ.instances[o.inst]? with
  | none => rfl
  | some i =>
    dsimp only [Option.bind]
    cases (P i)[o.pos]? with
    | none => rfl
    | some x =>
      cases x with
      | term t => rfl
      | literal a =>
        simp [mapItem, mapLiteral, Term.mapSymbols_rename]

/-- **The equations do not see the heads**: over two families whose lists have, position by
position, the same kind of item and arguments related by `ψ`, an interaction has the images of
its equations. -/
theorem equations_mapClause (hP : ∀ i, P' i = mapClause (hd i) ψ (P i)) (δ : Interaction ι) :
    δ.equations P' = (δ.equations P).map (Equation.mapSymbols ψ) := by
  simp only [Interaction.equations, argument_mapClause hP, List.map_filterMap]
  refine List.filterMap_congr rfl fun l _ => ?_
  cases δ.argument P l.1 <;> cases δ.argument P l.2 <;> rfl

/-- **Solvability with heads that vary by position** (S4): the image family has the solvable
interactions of the family, for an injective map of the symbols inside terms. -/
theorem solvable_mapClause_iff (hP : ∀ i, P' i = mapClause (hd i) ψ (P i))
    (hψ : Function.Injective ψ) (δ : Interaction ι) : δ.Solvable P' ↔ δ.Solvable P := by
  simp only [Interaction.Solvable, equations_mapClause hP]
  exact ⟨fun ⟨_, hρ⟩ => ⟨_, solves_pull hψ hρ⟩, fun ⟨_, hρ⟩ => ⟨_, solves_mapSymbols hρ ψ⟩⟩

/-- Over the mapped family an interaction has the same occurrences. -/
theorem occurrences_mapClause (hP : ∀ i, P' i = mapClause (hd i) ψ (P i))
    (δ : Interaction ι) : δ.occurrences P' = δ.occurrences P := by
  simp only [Interaction.occurrences, hP, mapClause, List.length_mapIdx]

/-- Over the mapped family an interaction has the same unlinked occurrences. -/
theorem unlinked_mapClause (hP : ∀ i, P' i = mapClause (hd i) ψ (P i)) (δ : Interaction ι) :
    δ.unlinked P' = δ.unlinked P := by
  simp only [Interaction.unlinked, occurrences_mapClause hP]

end Families

/-! ## Colours -/

/-- The colours of the symbols (M1): `inner f` for a literal of the inside linked inside it,
`outer f s` for a literal linked across, `s` the sign of the inside's literal, and `orig f` for a
literal of the context linked inside it, and for every symbol inside a term. -/
inductive Colour (S : Type u) where
  /-- A literal of the inside linked inside it. -/
  | inner (f : S)
  /-- A literal linked across, with the sign of the inside's literal. -/
  | outer (f : S) (s : Sign)
  /-- A literal of the context linked inside it, or a symbol inside a term. -/
  | orig (f : S)
  deriving DecidableEq

namespace Colour

variable {S : Type u}

/-- The symbol of a colour. -/
def decolour : Colour S → S
  | inner f => f
  | outer f _ => f
  | orig f => f

/-- `orig` is injective. -/
theorem orig_injective : Function.Injective (orig : S → Colour S) :=
  fun _ _ h => by cases h; rfl

/-- The inner colours. -/
def IsInner : Colour S → Prop
  | inner _ => True
  | _ => False

end Colour

section Sides

variable {S : Type u}

/-- The head of a literal of the inside (M2): `(outer f s)⁺` at an outer position, `(inner f)ˢ`
otherwise. -/
def insideHead (b : Bool) (s : Sign) (f : S) : Sign × Colour S :=
  if b then (.pos, .outer f s) else (s, .inner f)

/-- The head of a literal of the context (M3): `(outer f s̄)⁻` at an outer position, `(orig f)ˢ`
otherwise. -/
def contextHead (b : Bool) (s : Sign) (f : S) : Sign × Colour S :=
  if b then (.neg, .outer f s.flip) else (s, .orig f)

/-- The head on a side: the context's on the left, the inside's on the right. -/
def sideHead (left b : Bool) : Sign → S → Sign × Colour S :=
  if left then contextHead b else insideHead b

/-- No head of the context is inner. -/
theorem not_isInner_contextHead (b : Bool) (s : Sign) (f : S) :
    ¬ (contextHead b s f).2.IsInner := by
  cases b <;> simp [contextHead, Colour.IsInner]

/-- Arguments along an injective map of symbols have a common instance exactly when the
arguments do. -/
theorem exists_subst_mapSymbols_iff {S' : Type v} {ψ : S → S'} (hψ : Function.Injective ψ)
    (t t' : Term S) :
    (∃ ρ τ : ℕ → Term S', (Term.mapSymbols ψ t).subst ρ = (Term.mapSymbols ψ t').subst τ) ↔
      ∃ ρ τ : ℕ → Term S, t.subst ρ = t'.subst τ := by
  constructor
  · rintro ⟨ρ, τ, he⟩
    refine ⟨fun x => Term.pull ψ (ρ x), fun x => Term.pull ψ (τ x), ?_⟩
    rw [← Term.pull_subst_mapSymbols hψ, ← Term.pull_subst_mapSymbols hψ, he]
  · rintro ⟨ρ, τ, he⟩
    refine ⟨fun x => Term.mapSymbols ψ (ρ x), fun x => Term.mapSymbols ψ (τ x), ?_⟩
    rw [← Term.mapSymbols_subst, ← Term.mapSymbols_subst, he]

/-- A sign is the flip of another exactly when the two differ. -/
private theorem eq_flip_iff_ne {s s' : Sign} : s = s'.flip ↔ s ≠ s' := by
  cases s <;> cases s' <;> decide

/-- The flip of a sign is another sign exactly when the two differ. -/
private theorem flip_eq_iff_ne {s s' : Sign} : s.flip = s' ↔ s ≠ s' := by
  cases s <;> cases s' <;> decide

/-- **Complementarity on each colour** (S1, S2): two coloured literals are complementary exactly
when the literals are, and both positions are outer exactly when the two sides differ. -/
theorem complementary_sideHead_iff (l₁ b₁ l₂ b₂ : Bool) (a₁ a₂ : Literal S) :
    (mapLiteral (sideHead l₁ b₁) Colour.orig a₁).Complementary
        (mapLiteral (sideHead l₂ b₂) Colour.orig a₂) ↔
      a₁.Complementary a₂ ∧ b₁ = decide (l₁ ≠ l₂) ∧ b₂ = decide (l₁ ≠ l₂) := by
  obtain ⟨s₁, f₁, t₁⟩ := a₁
  obtain ⟨s₂, f₂, t₂⟩ := a₂
  have hU := exists_subst_mapSymbols_iff Colour.orig_injective t₁ t₂
  simp only [Literal.Complementary, mapLiteral] at hU ⊢
  rw [hU]
  cases l₁ <;> cases b₁ <;> cases l₂ <;> cases b₂ <;>
    simp [sideHead, insideHead, contextHead, eq_flip_iff_ne, flip_eq_iff_ne] <;> tauto

end Sides

/-! ## The coloured programmes -/

section Programmes

variable {S : Type u}

/-- Position `k` of a list holds a literal. -/
def IsLiteralAt (c : Clause S) (k : ℕ) : Prop :=
  ∃ a, c[k]? = some (.literal a)

/-- A choice of the outer positions of a list among its literal positions (M2, M3, S6): one for
each subset of the literal positions, as the colouring reads only those. -/
def OuterPositions (c : Clause S) : Type :=
  {χ : ℕ → Bool // ∀ k, χ k = true → IsLiteralAt c k}

variable {ι κ : Type v}

/-- The indices of `X#`: an index of `X` with the outer positions of its list. -/
abbrev InsideIndex (X : Programme ι S) : Type v :=
  Σ i : ι, OuterPositions (X.values i)

/-- The indices of `W#`: an index of `W` with the outer positions of its list. -/
abbrev ContextIndex (W : Programme κ S) : Type v :=
  Σ j : κ, OuterPositions (W.values j)

/-- **The coloured inside** `X#` (M2): at the index `(i, χ)`, the labelled list of `i` with
`f^s(t)` coloured `(outer f s)⁺(orig t)` at the outer positions and `(inner f)^s(orig t)` at the
others, terms along `orig`, labels as values; every literal is required. -/
def inside (X : Programme ι S) : Programme (InsideIndex X) (Colour S) where
  clauses y := mapLabelledClause (fun k => insideHead (y.2.1 k)) Colour.orig (X.clauses y.1)
  requirement _ := True
  closedUnderRenaming _ _ _ _ := trivial
  representationInvariant _ _ _ := trivial

/-- **The coloured context** `W#` (M3): at the index `(j, χ)`, the labelled list of `j` with
`f^s(t)` coloured `(outer f s̄)⁻(orig t)` at the outer positions and `(orig f)^s(orig t)` at the
others; every literal whose symbol is not inner is required. -/
def context (W : Programme κ S) : Programme (ContextIndex W) (Colour S) where
  clauses y := mapLabelledClause (fun k => contextHead (y.2.1 k)) Colour.orig (W.clauses y.1)
  requirement a := ¬ a.symbol.IsInner
  closedUnderRenaming a a' h ha := by
    obtain ⟨⟨σ, rfl⟩, -⟩ := h
    exact ha
  representationInvariant y a h := by
    obtain ⟨b, hb, -, hab, -⟩ := h
    rw [hab]
    rw [labels_mapLabelledClause, mapClause, List.mem_mapIdx] at hb
    obtain ⟨k, hk, hkb⟩ := hb
    revert hkb
    cases (W.clauses y.1).labels[k] with
    | term t => simp [mapItem]
    | literal a₀ =>
      intro hkb
      cases Item.literal.inj hkb
      exact not_isInner_contextHead _ _ _

/-- **`W#` avoids the inner colours**, as staging at them needs. -/
theorem context_avoids (W : Programme κ S) : (context W).Avoids Colour.IsInner :=
  fun _ ha => ha

/-- Forget the colourings of the indices (M4). -/
def decolourIndex {X : Programme ι S} {W : Programme κ S} :
    ContextIndex W ⊕ InsideIndex X → κ ⊕ ι :=
  Sum.map Sigma.fst Sigma.fst

/-- The map of heads at a coloured index: the context's on the left, the inside's on the right,
each read at the position's colour. -/
def headAt {X : Programme ι S} {W : Programme κ S} :
    ContextIndex W ⊕ InsideIndex X → ℕ → Sign → S → Sign × Colour S
  | .inl y, k => contextHead (y.2.1 k)
  | .inr y, k => insideHead (y.2.1 k)

variable {X : Programme ι S} {W : Programme κ S}

/-- The labelled list of `W# + X#` at a coloured index: that of its index, coloured. -/
theorem clauses_union (y : ContextIndex W ⊕ InsideIndex X) :
    ((context W).union (inside X)).clauses y =
      mapLabelledClause (headAt y) Colour.orig ((W.union X).clauses (decolourIndex y)) := by
  cases y <;> rfl

/-- The values of `W# + X#` at a coloured index: those of its index, coloured. -/
theorem values_union (y : ContextIndex W ⊕ InsideIndex X) :
    ((context W).union (inside X)).values y =
      mapClause (headAt y) Colour.orig ((W.union X).values (decolourIndex y)) :=
  by simp only [Programme.values, clauses_union, values_mapLabelledClause]

/-- The labels of `W# + X#` at a coloured index: those of its index, coloured. -/
theorem labels_union (y : ContextIndex W ⊕ InsideIndex X) :
    ((context W).union (inside X)).labels y =
      mapClause (headAt y) Colour.orig ((W.union X).labels (decolourIndex y)) :=
  by simp only [Programme.labels, clauses_union, labels_mapLabelledClause]

/-- The outer positions of a coloured index. -/
def outerOf : ContextIndex W ⊕ InsideIndex X → ℕ → Bool
  | .inl y => y.2.1
  | .inr y => y.2.1

/-- An outer position of a coloured index holds a literal of the list of its index. -/
theorem isLiteralAt_of_outerOf {y : ContextIndex W ⊕ InsideIndex X} {k : ℕ}
    (h : outerOf y k = true) : IsLiteralAt ((W.union X).values (decolourIndex y)) k := by
  cases y with
  | inl y => exact y.2.2 k h
  | inr y => exact y.2.2 k h

/-- A coloured index is its index with its outer positions. -/
theorem eq_of_decolourIndex_eq {y y' : ContextIndex W ⊕ InsideIndex X}
    (h : decolourIndex y = decolourIndex y') (h' : ∀ k, outerOf y k = outerOf y' k) : y = y' := by
  rcases y with ⟨j, χ⟩ | ⟨i, χ⟩ <;> rcases y' with ⟨j', χ'⟩ | ⟨i', χ'⟩ <;>
    simp only [decolourIndex, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h
  · subst h
    have e : χ = χ' := Subtype.ext (funext h')
    subst e
    rfl
  · subst h
    have e : χ = χ' := Subtype.ext (funext h')
    subst e
    rfl

end Programmes

/-! ## Interactions over the coloured union -/

section Interactions

/-- Instance `n` of an interaction over a union lies on the left. -/
def leftAt {α β : Type v} (δ : Interaction (α ⊕ β)) (n : ℕ) : Bool :=
  match δ.instances[n]? with
  | some (.inl _) => true
  | _ => false

/-- Reindexing along a map of each side keeps the side of each instance. -/
theorem leftAt_reindex {α β α' β' : Type v} (f : α → α') (g : β → β') (δ : Interaction (α ⊕ β))
    (n : ℕ) : leftAt (δ.reindex (Sum.map f g)) n = leftAt δ n := by
  simp only [leftAt, Interaction.reindex_instances, List.getElem?_map]
  cases δ.instances[n]? with
  | none => rfl
  | some x => cases x <;> rfl

variable {S : Type u} {ι κ : Type v} {X : Programme ι S} {W : Programme κ S}

/-- The position of an occurrence of a coloured interaction is outer. -/
def outerAt (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) (o : Occurrence) : Bool :=
  (δ.instances[o.inst]?.map fun y => outerOf y o.pos).getD false

/-- The bit of an occurrence is the bit of its instance's index at its position. -/
theorem outerAt_eq {δ : Interaction (ContextIndex W ⊕ InsideIndex X)} {o : Occurrence}
    {y : ContextIndex W ⊕ InsideIndex X} (hy : δ.instances[o.inst]? = some y) :
    outerAt δ o = outerOf y o.pos := by
  rw [outerAt, hy]
  rfl

/-- **Decolouring** (M4): the indices of a coloured interaction along `decolourIndex`, the links
kept. -/
def decolour (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) : Interaction (κ ⊕ ι) :=
  δ.reindex decolourIndex

/-- Decolouring keeps the links. -/
@[simp] theorem decolour_links (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) :
    (decolour δ).links = δ.links := rfl

/-- Decolouring keeps the side of each instance. -/
theorem leftAt_decolour (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) (n : ℕ) :
    leftAt (decolour δ) n = leftAt δ n :=
  leftAt_reindex _ _ δ n

/-- The coloured literal at an occurrence: the literal of the decoloured interaction, with the
head of its side and colour. -/
theorem literal_union (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) (o : Occurrence) :
    δ.literal ((context W).union (inside X)).values o =
      (δ.literal (fun y => (W.union X).values (decolourIndex y)) o).map
        (mapLiteral (sideHead (leftAt δ o.inst) (outerAt δ o)) Colour.orig) := by
  simp only [Interaction.literal, item_mapClause values_union, Interaction.item_eq_bind, leftAt,
    outerAt]
  cases δ.instances[o.inst]? with
  | none => rfl
  | some y =>
    dsimp only [Option.bind]
    cases y with
    | inl y =>
      cases ((W.union X).values (decolourIndex (Sum.inl y)))[o.pos]? with
      | none => rfl
      | some x => cases x <;> rfl
    | inr y =>
      cases ((W.union X).values (decolourIndex (Sum.inr y)))[o.pos]? with
      | none => rfl
      | some x => cases x <;> rfl

/-- The colours at the two ends of each link read whether the link crosses. -/
def LinksRead (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) : Prop :=
  ∀ l ∈ δ.links, outerAt δ l.1 = decide (leftAt δ l.1.inst ≠ leftAt δ l.2.inst) ∧
    outerAt δ l.2 = decide (leftAt δ l.1.inst ≠ leftAt δ l.2.inst)

/-- **Admissibility** (S1 to S3): a coloured interaction is admissible on all symbols exactly when
its decolouring is and the colours at the ends of each link read whether it crosses. -/
theorem admissible_union_iff {δ : Interaction (ContextIndex W ⊕ InsideIndex X)} :
    δ.Admissible ((context W).union (inside X)).values (fun _ => True) ↔
      (decolour δ).Admissible (W.union X).values (fun _ => True) ∧ LinksRead δ := by
  rw [decolour, Interaction.admissible_reindex_iff
    (P := fun y => (W.union X).values (decolourIndex y)) (fun _ => rfl)]
  have key : ∀ l : Link,
      (∃ a b, δ.literal ((context W).union (inside X)).values l.1 = some a ∧
        δ.literal ((context W).union (inside X)).values l.2 = some b ∧ True ∧
          a.Complementary b) ↔
      (∃ a b, δ.literal (fun y => (W.union X).values (decolourIndex y)) l.1 = some a ∧
        δ.literal (fun y => (W.union X).values (decolourIndex y)) l.2 = some b ∧ True ∧
          a.Complementary b) ∧
        outerAt δ l.1 = decide (leftAt δ l.1.inst ≠ leftAt δ l.2.inst) ∧
          outerAt δ l.2 = decide (leftAt δ l.1.inst ≠ leftAt δ l.2.inst) := by
    intro l
    rw [literal_union, literal_union]
    cases δ.literal (fun y => (W.union X).values (decolourIndex y)) l.1 with
    | none => simp
    | some a =>
      cases δ.literal (fun y => (W.union X).values (decolourIndex y)) l.2 with
      | none => simp
      | some b => simp [complementary_sideHead_iff]
  constructor
  · intro h
    exact ⟨⟨h.nonempty, fun l hl => ((key l).1 (h.complementary l hl)).1, h.disjoint,
      h.connected⟩, fun l hl => ((key l).1 (h.complementary l hl)).2⟩
  · rintro ⟨h, hb⟩
    exact ⟨h.nonempty, fun l hl => (key l).2 ⟨h.complementary l hl, hb l hl⟩, h.disjoint,
      h.connected⟩

/-- **Solvability** (S4): a coloured interaction is solvable exactly when its decolouring is. -/
theorem solvable_union_iff {δ : Interaction (ContextIndex W ⊕ InsideIndex X)} :
    δ.Solvable ((context W).union (inside X)).values ↔
      (decolour δ).Solvable (W.union X).values := by
  rw [decolour, Interaction.solvable_reindex_iff
    (P := fun y => (W.union X).values (decolourIndex y)) (fun _ => rfl)]
  exact solvable_mapClause_iff values_union Colour.orig_injective δ

/-- An occurrence has a literal label exactly when it has one in the decolouring. -/
theorem literal_labels_isSome (δ : Interaction (ContextIndex W ⊕ InsideIndex X)) (o : Occurrence) :
    (δ.literal ((context W).union (inside X)).labels o).isSome =
      ((decolour δ).literal (W.union X).labels o).isSome := by
  rw [decolour, Interaction.literal_reindex
    (P := fun y => (W.union X).labels (decolourIndex y)) (fun _ => rfl)]
  exact literal_isSome_mapClause labels_union δ o

/-- **Completeness** (S5): when `X` requires every literal, both requirements contain every
literal, and a coloured interaction is complete on all symbols exactly when its decolouring is. -/
theorem complete_union_iff (hX : ∀ a, X.requirement a)
    {δ : Interaction (ContextIndex W ⊕ InsideIndex X)} :
    ((context W).union (inside X)).Complete (fun _ => True) δ ↔
      (W.union X).Complete (fun _ => True) (decolour δ) := by
  constructor
  · intro h o a ha _
    have hs := literal_labels_isSome δ o
    rw [ha, Option.isSome_some] at hs
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 hs
    exact h o a' ha' ⟨trivial, Or.inr trivial⟩
  · intro h o a ha _
    have hs := literal_labels_isSome δ o
    rw [ha, Option.isSome_some] at hs
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 hs.symm
    exact h o a' ha' ⟨trivial, Or.inr (hX a')⟩

/-- **Acceptance** (K1): when `X` requires every literal, a coloured interaction is accepted on
all symbols over `W# + X#` exactly when its decolouring is accepted on all symbols over `W + X`
and the colours at the ends of each link read whether it crosses. -/
theorem accepted_union_iff (hX : ∀ a, X.requirement a)
    {δ : Interaction (ContextIndex W ⊕ InsideIndex X)} :
    ((context W).union (inside X)).Accepted (fun _ => True) δ ↔
      (W.union X).Accepted (fun _ => True) (decolour δ) ∧ LinksRead δ := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := admissible_union_iff.1 h.admissible
    exact ⟨⟨ha, solvable_union_iff.1 h.solvable, (complete_union_iff hX).1 h.complete⟩, hb⟩
  · rintro ⟨h, hb⟩
    exact ⟨admissible_union_iff.2 ⟨h.admissible, hb⟩, solvable_union_iff.2 h.solvable,
      (complete_union_iff hX).2 h.complete⟩

end Interactions

/-! ## The colouring by partners -/

section Colouring

open Classical

variable {S : Type u} {ι κ : Type v}

/-- Position `k` of instance `n` is outer (M5): it holds a literal of `c`, and its partner lies
on the other side. -/
noncomputable def outerBit (ε : Interaction (κ ⊕ ι)) (c : Clause S) (n k : ℕ) : Bool :=
  decide (IsLiteralAt c k ∧ ∃ o, ε.Linked ⟨n, k⟩ o ∧ leftAt ε o.inst ≠ leftAt ε n)

/-- A position whose bit is outer holds a literal. -/
theorem isLiteralAt_of_outerBit {ε : Interaction (κ ⊕ ι)} {c : Clause S} {n k : ℕ}
    (h : outerBit ε c n k = true) : IsLiteralAt c k :=
  (of_decide_eq_true h).1

/-- The outer positions of instance `n`, with the list `c`. -/
noncomputable def outerPositions (ε : Interaction (κ ⊕ ι)) (n : ℕ) (c : Clause S) :
    OuterPositions c :=
  ⟨fun k => outerBit ε c n k, fun _ h => isLiteralAt_of_outerBit h⟩

variable (W : Programme κ S) (X : Programme ι S)

/-- The coloured index of instance `n`. -/
noncomputable def colourIndex (ε : Interaction (κ ⊕ ι)) (n : ℕ) :
    κ ⊕ ι → ContextIndex W ⊕ InsideIndex X
  | .inl j => .inl ⟨j, outerPositions ε n (W.values j)⟩
  | .inr i => .inr ⟨i, outerPositions ε n (X.values i)⟩

/-- **The colouring by partners** (M5): each instance coloured at its outer positions, the links
kept. -/
noncomputable def colour (ε : Interaction (κ ⊕ ι)) :
    Interaction (ContextIndex W ⊕ InsideIndex X) where
  instances := ε.instances.mapIdx (colourIndex W X ε)
  links := ε.links

variable {W X}

/-- The coloured index of an instance decolours to its index. -/
theorem decolourIndex_colourIndex (ε : Interaction (κ ⊕ ι)) (n : ℕ) (x : κ ⊕ ι) :
    decolourIndex (colourIndex W X ε n x) = x := by
  cases x <;> rfl

/-- The bits of the coloured index of an instance are those read off the links. -/
theorem outerOf_colourIndex (ε : Interaction (κ ⊕ ι)) (n : ℕ) (x : κ ⊕ ι) (k : ℕ) :
    outerOf (colourIndex W X ε n x) k = outerBit ε ((W.union X).values x) n k := by
  cases x <;> rfl

/-- Decolouring undoes the colouring. -/
theorem decolour_colour (ε : Interaction (κ ⊕ ι)) : decolour (colour W X ε) = ε := by
  have h : (ε.instances.mapIdx (colourIndex W X ε)).map decolourIndex = ε.instances := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_map, List.getElem?_mapIdx]
    cases ε.instances[n]? with
    | none => rfl
    | some x => exact congrArg some (decolourIndex_colourIndex ε n x)
  show Interaction.mk ((ε.instances.mapIdx (colourIndex W X ε)).map decolourIndex) ε.links = ε
  rw [h]

/-- Colouring keeps the side of each instance. -/
theorem leftAt_colour (ε : Interaction (κ ⊕ ι)) (n : ℕ) :
    leftAt (colour W X ε) n = leftAt ε n := by
  rw [← leftAt_decolour, decolour_colour]

/-- In the colouring, the bit of an occurrence is the one read off the links. -/
theorem outerAt_colour {ε : Interaction (κ ⊕ ι)} {o : Occurrence} {x : κ ⊕ ι}
    (hx : ε.instances[o.inst]? = some x) :
    outerAt (colour W X ε) o = outerBit ε ((W.union X).values x) o.inst o.pos := by
  have hy : (colour W X ε).instances[o.inst]? = some (colourIndex W X ε o.inst x) := by
    show (ε.instances.mapIdx (colourIndex W X ε))[o.inst]? = _
    rw [List.getElem?_mapIdx, hx]
    rfl
  rw [outerAt_eq hy, outerOf_colourIndex]

/-- At a position linked to `o'`, the bit reads whether `o'` lies on the other side. -/
theorem outerBit_of_linked {ε : Interaction (κ ⊕ ι)} (hnd : ε.endpoints.Nodup) {c : Clause S}
    {o o' : Occurrence} (hl : ε.Linked o o') (hc : IsLiteralAt c o.pos) :
    outerBit ε c o.inst o.pos = decide (leftAt ε o.inst ≠ leftAt ε o'.inst) := by
  unfold outerBit
  rw [decide_eq_decide]
  constructor
  · rintro ⟨-, o'', hl', hne⟩
    rw [Interaction.Linked.eq_of_linked hnd hl' hl] at hne
    exact Ne.symm hne
  · intro hne
    exact ⟨hc, o', hl, Ne.symm hne⟩

/-- An occurrence that holds a literal lies at an instance with a literal at its position. -/
theorem exists_isLiteralAt {P : κ ⊕ ι → Clause S} {ε : Interaction (κ ⊕ ι)} {o : Occurrence}
    {a : Literal S} (h : ε.literal P o = some a) :
    ∃ x, ε.instances[o.inst]? = some x ∧ IsLiteralAt (P x) o.pos := by
  obtain ⟨x, hx, hk⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp h)
  exact ⟨x, hx, a, hk⟩

/-- The colouring of an admissible interaction reads, at the ends of each link, whether the link
crosses. -/
theorem linksRead_colour {ε : Interaction (κ ⊕ ι)}
    (h : ε.Admissible (W.union X).values fun _ => True) : LinksRead (colour W X ε) := by
  intro l hl
  obtain ⟨a, b, ha, hb, -⟩ := h.complementary l hl
  obtain ⟨x, hx, hxa⟩ := exists_isLiteralAt ha
  obtain ⟨y, hy, hyb⟩ := exists_isLiteralAt hb
  rw [leftAt_colour, leftAt_colour, outerAt_colour hx, outerAt_colour hy,
    outerBit_of_linked (o := l.1) (o' := l.2) h.disjoint (Or.inl hl) hxa,
    outerBit_of_linked (o := l.2) (o' := l.1) h.disjoint (Or.inr hl) hyb]
  exact ⟨rfl, decide_eq_decide.2 ne_comm⟩

/-- **The colouring of an accepted interaction is accepted** (K1). -/
theorem accepted_colour (hX : ∀ a, X.requirement a) {ε : Interaction (κ ⊕ ι)}
    (h : (W.union X).Accepted (fun _ => True) ε) :
    ((context W).union (inside X)).Accepted (fun _ => True) (colour W X ε) :=
  (accepted_union_iff hX).2 ⟨by rw [decolour_colour]; exact h, linksRead_colour h.admissible⟩

/-- **The colours are read off the links** (S1, M5): at each instance of an accepted coloured
interaction, the outer positions are the bits of its decolouring. -/
theorem outerBit_decolour (hX : ∀ a, X.requirement a)
    {δ : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ) {n : ℕ}
    {y : ContextIndex W ⊕ InsideIndex X} (hy : δ.instances[n]? = some y) (k : ℕ) :
    outerBit (decolour δ) ((W.union X).values (decolourIndex y)) n k = outerOf y k := by
  obtain ⟨hε, hb⟩ := (accepted_union_iff hX).1 h
  have hn : (decolour δ).instances[n]? = some (decolourIndex y) := by
    simp only [decolour, Interaction.reindex_instances, List.getElem?_map, hy, Option.map_some]
  have e : outerOf y k = outerAt δ ⟨n, k⟩ := (outerAt_eq (o := ⟨n, k⟩) hy).symm
  have hlink : ∀ o', (decolour δ).Linked ⟨n, k⟩ o' →
      outerOf y k = decide (leftAt δ n ≠ leftAt δ o'.inst) := by
    intro o' hl
    rw [e]
    rcases hl with hl | hl
    · exact (hb _ hl).1
    · exact (hb _ hl).2.trans (decide_eq_decide.2 ne_comm)
  unfold outerBit
  cases hk : outerOf y k with
  | true =>
    obtain ⟨a, ha⟩ := isLiteralAt_of_outerOf hk
    have hlv : (decolour δ).literal (W.union X).values ⟨n, k⟩ = some a :=
      Interaction.literal_eq_some.mpr (Interaction.item_eq_some.mpr ⟨_, hn, ha⟩)
    obtain ⟨b, -, hlb, -⟩ := Programme.literal_labels_of_values hlv
    obtain ⟨o', hl⟩ := Interaction.exists_linked_of_mem_endpoints
      (hε.complete ⟨n, k⟩ b hlb ⟨trivial, Or.inr (hX b)⟩)
    have hne := hlink o' hl
    rw [hk] at hne
    refine decide_eq_true ⟨⟨a, ha⟩, o', hl, ?_⟩
    rw [leftAt_decolour, leftAt_decolour]
    exact Ne.symm (of_decide_eq_true hne.symm)
  | false =>
    apply decide_eq_false
    rintro ⟨-, o', hl, hne⟩
    have := hlink o' hl
    rw [hk] at this
    rw [leftAt_decolour, leftAt_decolour] at hne
    exact absurd (Ne.symm hne) (of_decide_eq_false this.symm)

/-- **Colouring undoes decolouring on accepted interactions** (K1, S6): an accepted coloured
interaction is the colouring of its decolouring. As the outer positions are chosen among the
literal positions only, forgetting the colours is injective on accepted coloured interactions. -/
theorem colour_decolour (hX : ∀ a, X.requirement a)
    {δ : Interaction (ContextIndex W ⊕ InsideIndex X)}
    (h : ((context W).union (inside X)).Accepted (fun _ => True) δ) :
    colour W X (decolour δ) = δ := by
  have hi : (decolour δ).instances.mapIdx (colourIndex W X (decolour δ)) = δ.instances := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_mapIdx]
    cases hy : δ.instances[n]? with
    | none => simp [decolour, hy]
    | some y =>
      have hn : (decolour δ).instances[n]? = some (decolourIndex y) := by
        simp [decolour, hy]
      rw [hn, Option.map_some]
      congr 1
      exact eq_of_decolourIndex_eq (decolourIndex_colourIndex _ _ _) fun k => by
        rw [outerOf_colourIndex, outerBit_decolour hX h hy]
  show Interaction.mk ((decolour δ).instances.mapIdx (colourIndex W X (decolour δ))) δ.links = δ
  rw [hi]

end Colouring

end Contraction.PartnerColouring
