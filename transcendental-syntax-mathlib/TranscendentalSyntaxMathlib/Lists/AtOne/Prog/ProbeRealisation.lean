import TranscendentalSyntaxMathlib.Lists.AtOne.Identity
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Probes

/-!
# The realisation by probes

Paper I (Structure) at main 53df42cb, Theorem 6.20 (STR-120), *Full abstraction for weights*: the
realisation by probes in the proof of the "only if" of (1), for programmes whose groups are
trivial. With caps of weight `1` and degree `1`, the coefficient of `(Pat_u + W_K)^cp_Sym` at
`z^{n+k} M(K)`, for `K` the list of a pattern `p` of degree `n` with `k` literals, is `û(p)`,
at labelled lists (`gradedWeightedExecution_probe`) and at labelled configurations
(`configurationGradedWeightedExecution_probe`). These are the paper's
"`[z^{n+k} M(K)] μ((Pat_u + W_K)^cp_Sym) = û(n, K)`" and, for `K` empty,
"`[z^n ∅] μ((Pat_u)^cp_Sym) = û(n, ∅)`". The items are labelled P4 to P6, as in the plan of the
proof; P1 to P3 are those of `TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Probes`, and T1 and
T2 those of `TranscendentalSyntaxMathlib.Lists.AtOne.Prog.TransformWeights`.

* **The shape of accepted interactions** (P4; `literal_colouredProbe_cases`,
  `linked_colouredProbe_cases`, `mem_endpoints_of_literal_colouredProbe`, `origCap_of_reaches`,
  `exists_instanceIso_probeCapping`, `length_residualWith_of_caps`,
  `interactionDegree_of_caps`): on `W_K# + PatExt`, no two literals of patterns are
  complementary, as both are `(outer f s)⁺`; the literal of an outer cap, `(outer f s)⁻`, meets
  only the literal of a pattern with the sign `s` and the symbol `f`; and the literal of any other
  cap, coloured `orig`, meets only such a literal. Every literal is required, so it is linked. An
  accepted interaction with an instance of a pattern is therefore a star around that instance,
  isomorphic to the capping of its pattern by the caps its links choose (P4(b)); with no instance
  of a pattern, every instance is a cap, linked at its literal, and its residual has one marker
  for each instance (P4(a)).
* **Classes and weights** (P5; `instanceIso_probeCapping_apply`, `autCard_probeCapping`,
  `groupoidWeight_probeCapping`): an isomorphism between cappings fixes the instance of the
  pattern, the only one, and each cap, by its link; so a capping has one automorphism, and with
  caps of weight `1` it weighs as its pattern.
* **The realisation** (P6; `ownCaps`, `capsMatch_ownCaps`, `eq_of_capsMatch`,
  `gradedWeightedExecution_probe`, `label_cases_residual`,
  `configurationGradedWeightedExecution_probe`): by T2 at `W := W_K`, the coefficient is that of
  `W_K# + PatExt_û` at `M(K)` read over the colours, a sum over classes. The capping of `p` by its
  own caps counts, with the weight `û(p)`. No other class does: a class with no instance of a
  pattern has degree equal to its number of instances, which equals the length `k` of its
  residual, while `n + k > k`; a capping of `q` with the residual of `p` has `q.clause` a variant of
  `K` (P2) and degree `q.degree + k`, so `q = p`, and matching caps are unique. At labelled
  configurations, the labels of a residual of `W_K + Pat` are literals or markers of heads, so a
  residual with the labelled configuration of `M(K)` is a variant of `M(K)` (P2).

Readings:
* R3. The realisation is proved through T2, the identity of Lemma A.15 in coloured form, and not
  by the paper's direct argument on `Γ` and `Δ`. The paper's step "the `Δ` without a link is a
  single instance, and those with a link are the derivations" is T1, which T2 uses.
* R4. The hypotheses are those of the paper: trivial groups, and caps of weight `1` and degree
  `1`. No finiteness is used.

Core declarations used: `Interaction.Admissible`, `Interaction.Admissible.nonempty`,
`Interaction.Admissible.complementary`, `Interaction.Admissible.disjoint`,
`Interaction.Admissible.connected`, `Interaction.Linked`, `Interaction.Linked.symm`,
`Interaction.Reaches`, `Interaction.literal`, `Interaction.endpoints`, `Interaction.unlinked`,
`Interaction.item_eq_some`, `Interaction.literal_eq_some`, `Interaction.mem_endpoints`,
`Interaction.mem_unlinked`, `Interaction.mem_occurrences_iff`, `Interaction.unlinked_nodup`,
`Interaction.unifier`, `Programme.union`, `Programme.values`, `Programme.labels`,
`Programme.Accepted`, `Programme.Accepted.admissible`, `Programme.Accepted.solvable`,
`Programme.Accepted.complete`, `Programme.residualWith`, `Programme.residual`,
`Programme.residual_variant`, `Programme.labelledAt`, `Programme.label_mem_of_mem_residualWith`,
`Programme.union_labels`, `Programme.literal_labels_of_values`, `ProgrammeExecution`,
`ProgrammeExecution.mk`, `ProgrammeExecution.rep`, `ProgrammeExecution.rep_accepted`,
`ProgrammeExecution.mk_rep`, `ProgrammeExecution.mk_eq_mk`, `ProgrammeExecution.residual`,
`ProgrammeExecution.residual_mk`, `LabelledClause.values`, `LabelledClause.Variant`,
`LabelledClause.Variant.symm`, `LabelledClause.Variant.trans`, `LabelledClause.Variant.values`,
`Clause.Variant`, `Clause.Variant.length_eq`, `Sign.flip`. Package declarations used:
`AtOne.exists_linked_of_adjacent`, `AtOne.exists_linked_of_mem_endpoints`,
`AtOne.eq_of_linked_of_linked`, `AtOne.closedEmbed_labels`, `AtOne.Term.mapSymbols`, `InstanceIso`,
`InstanceIso.toIso`, `InstanceIso.toEquiv`, `InstanceIso.index_eq`, `InstanceIso.linked_iff`,
`InstanceIso.autCard`, `InstanceIso.autCard_eq_one_iff`, `linksAtInstances_of_admissible`,
`interactionWeight`, `interactionDegree`, `interactionDegree_eq`, `groupoidWeight`,
`groupoidWeight_rep_mk`, `classDegree`, `classDegree_mk_of_accepted`, `gradedWeightedExecution`,
`configurationGradedWeightedExecution`, `LabelledClause.configuration`,
`LabelledClause.configuration_eq_of_variant`, `Configuration.mk`, `Configuration.mk_out`,
`mk_eq_mk_of_clauseVariant`, `Item.head`, from `Patterns.lean` `Pattern`, `Pattern.ext`,
`Pattern.degree`, `Pattern.config`, `Pattern.one_le_degree`, `Pattern.clause`,
`Pattern.listOfLiterals_clause`, `Pattern.programme`, `Pattern.transform`, from
`PartnerColouring.lean` `Colour`, `mapLiteral`, `mapItem`, `contextHead`, `insideHead`,
`ContextIndex`, from `PartnerColouringClasses.lean` `origClause`, `variant_of_origClause`, from
`TransformWeights.lean` `gradedWeightedExecution_union_transform`, and from `Probes.lean`
`capClause`, `ProbeIndex`, `probe`, `labels_probe`, `markerClause`, `MarkerLabelled`,
`markerClause_variant_iff`, `markerLabelled_of_mem_markerClause`, `variant_of_configuration_eq`,
`eq_outerCap`, `colouredProbe`, `getElem?_clauses_colouredProbe_inl`,
`getElem?_values_colouredProbe_inl`, `getElem?_values_colouredProbe_inr`, `probeCapping`,
`CapsMatch`, `probeCapping_length`, `mem_probeCapping_links`, `instances_probeCapping_succ`,
`instances_probeCapping_succ_of_le`, `accepted_probeCapping`, `residual_probeCapping_variant`,
`interactionDegree_probeCapping`, `linksAtInstances_probeCapping`. Constructors, generated lemmas,
and the fields of terms, literals, items, occurrences, interactions and labelled items and
expressions are not listed.
-/

namespace Contraction

open TranscendentalSyntax PartnerColouring FiniteUnification
open scoped ENNReal

universe u

variable {Symbol : Type u} {K : Clause Symbol}

/-! ## The literals and links of the coloured probe -/

section Shape

variable {δ : Interaction (ContextIndex (probe K) ⊕ Pattern Symbol)}

/-- The literal of a cap coloured outer: `(outer f s)⁻(x)`. -/
theorem mapLiteral_contextHead_true (s : Sign) (f : Symbol) :
    mapLiteral (contextHead true) Colour.orig (⟨s.flip, f, .var 0⟩ : Literal Symbol) =
      ⟨.neg, .outer f s, .var 0⟩ := by
  simp [mapLiteral, contextHead]

/-- The literal of a cap coloured `orig`: `(orig f)^{s̄}(x)`. -/
theorem mapLiteral_contextHead_false (s : Sign) (f : Symbol) :
    mapLiteral (contextHead false) Colour.orig (⟨s.flip, f, .var 0⟩ : Literal Symbol) =
      ⟨s.flip, .orig f, .var 0⟩ := by
  simp [mapLiteral, contextHead]

/-- The literal of a cap, coloured. -/
theorem literal_colouredProbe_inl {x : ℕ} {y : ContextIndex (probe K)}
    (hx : δ.instances[x]? = some (.inl y)) :
    δ.literal (colouredProbe K).values ⟨x, 0⟩ =
      some (mapLiteral (contextHead (y.2.1 0)) Colour.orig ⟨y.1.1.1.flip, y.1.1.2, .var 0⟩) := by
  refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hx, ?_⟩)
  rw [getElem?_values_colouredProbe_inl]
  rfl

/-- A literal of a pattern, coloured outer. -/
theorem literal_colouredProbe_inr {x : ℕ} {p : Pattern Symbol}
    (hx : δ.instances[x]? = some (.inr p)) {k : ℕ} {b : Literal Symbol}
    (hb : p.clause[k]? = some (.literal b)) :
    δ.literal (colouredProbe K).values ⟨x, k⟩ =
      some (mapLiteral (insideHead true) Colour.orig b) := by
  refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hx, ?_⟩)
  rw [getElem?_values_colouredProbe_inr, hb]
  rfl

/-- **The literals of `W_K# + PatExt`** (P4): at a pattern, a literal of its list coloured
`(outer f s)⁺`; at a cap, its one literal, coloured `(outer f s)⁻` if it is outer and
`(orig f)^{s̄}` otherwise. -/
theorem literal_colouredProbe_cases {o : Occurrence} {a : Literal (Colour Symbol)}
    (ha : δ.literal (colouredProbe K).values o = some a) :
    (∃ p b, δ.instances[o.inst]? = some (.inr p) ∧ p.clause[o.pos]? = some (.literal b) ∧
        a = ⟨.pos, .outer b.symbol b.sign, AtOne.Term.mapSymbols Colour.orig b.arg⟩) ∨
      (∃ y, δ.instances[o.inst]? = some (.inl y) ∧ o.pos = 0 ∧ y.2.1 0 = true ∧
        a = ⟨.neg, .outer y.1.1.2 y.1.1.1, .var 0⟩) ∨
      (∃ y, δ.instances[o.inst]? = some (.inl y) ∧ o.pos = 0 ∧ y.2.1 0 = false ∧
        a = ⟨y.1.1.1.flip, .orig y.1.1.2, .var 0⟩) := by
  obtain ⟨x, hx, hk⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
  cases x with
  | inr p =>
    left
    rw [getElem?_values_colouredProbe_inr] at hk
    obtain ⟨z, hz, hza⟩ := Option.map_eq_some_iff.1 hk
    cases z with
    | term t => simp [mapItem] at hza
    | literal b =>
      refine ⟨p, b, hx, hz, ?_⟩
      simp only [mapItem, Item.literal.injEq] at hza
      rw [← hza]
      rfl
  | inl y =>
    right
    rw [getElem?_values_colouredProbe_inl] at hk
    match h : o.pos, hk with
    | 0, hk =>
      simp only [capClause, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        mapItem, Item.literal.injEq] at hk
      cases hb : y.2.1 0
      · rw [hb, mapLiteral_contextHead_false] at hk
        exact Or.inr ⟨y, hx, rfl, hb, hk.symm⟩
      · rw [hb, mapLiteral_contextHead_true] at hk
        exact Or.inl ⟨y, hx, rfl, hb, hk.symm⟩
    | 1, hk => simp [capClause, mapItem] at hk
    | k + 2, hk => simp [capClause] at hk

/-- **The links of `W_K# + PatExt`** (P4): every link joins a literal of a pattern to the
literal of an outer cap with its sign and its symbol, or the literals of two caps that are not
outer: no two literals of patterns are complementary, as both are `(outer f s)⁺`, and the literal
of an outer cap is `(outer f s)⁻`, while that of another cap is coloured `orig`. -/
theorem linked_colouredProbe_cases {A : Colour Symbol → Prop}
    (hδ : δ.Admissible (colouredProbe K).values A) {o o' : Occurrence} (h : δ.Linked o o') :
    (∃ p b y, δ.instances[o.inst]? = some (.inr p) ∧ p.clause[o.pos]? = some (.literal b) ∧
        δ.instances[o'.inst]? = some (.inl y) ∧ y.2.1 0 = true ∧ o'.pos = 0 ∧
        y.1.1 = (b.sign, b.symbol)) ∨
      (∃ p b y, δ.instances[o'.inst]? = some (.inr p) ∧ p.clause[o'.pos]? = some (.literal b) ∧
        δ.instances[o.inst]? = some (.inl y) ∧ y.2.1 0 = true ∧ o.pos = 0 ∧
        y.1.1 = (b.sign, b.symbol)) ∨
      (∃ y y', δ.instances[o.inst]? = some (.inl y) ∧ y.2.1 0 = false ∧
        δ.instances[o'.inst]? = some (.inl y') ∧ y'.2.1 0 = false) := by
  have key : ∀ l ∈ δ.links,
      (∃ p b y, δ.instances[l.1.inst]? = some (.inr p) ∧
        p.clause[l.1.pos]? = some (.literal b) ∧ δ.instances[l.2.inst]? = some (.inl y) ∧
        y.2.1 0 = true ∧ l.2.pos = 0 ∧ y.1.1 = (b.sign, b.symbol)) ∨
      (∃ p b y, δ.instances[l.2.inst]? = some (.inr p) ∧
        p.clause[l.2.pos]? = some (.literal b) ∧ δ.instances[l.1.inst]? = some (.inl y) ∧
        y.2.1 0 = true ∧ l.1.pos = 0 ∧ y.1.1 = (b.sign, b.symbol)) ∨
      (∃ y y', δ.instances[l.1.inst]? = some (.inl y) ∧ y.2.1 0 = false ∧
        δ.instances[l.2.inst]? = some (.inl y') ∧ y'.2.1 0 = false) := by
    intro l hl
    obtain ⟨a, b, ha, hb, -, hs, hsym, -⟩ := hδ.complementary l hl
    rcases literal_colouredProbe_cases ha with
      ⟨p, c, hp, hc, rfl⟩ | ⟨y, hy, h0, hy1, rfl⟩ | ⟨y, hy, h0, hy1, rfl⟩ <;>
    rcases literal_colouredProbe_cases hb with
      ⟨p', c', hp', hc', rfl⟩ | ⟨y', hy', h0', hy1', rfl⟩ | ⟨y', hy', h0', hy1', rfl⟩
    · exact (hs rfl).elim
    · simp only [Colour.outer.injEq] at hsym
      exact Or.inl ⟨p, c, y', hp, hc, hy', hy1', h0', Prod.ext hsym.2.symm hsym.1.symm⟩
    · simp at hsym
    · simp only [Colour.outer.injEq] at hsym
      exact Or.inr (Or.inl ⟨p', c', y, hp', hc', hy, hy1, h0, Prod.ext hsym.2 hsym.1⟩)
    · exact (hs rfl).elim
    · simp at hsym
    · simp at hsym
    · simp at hsym
    · exact Or.inr (Or.inr ⟨y, y', hy, hy1, hy', hy1'⟩)
  rcases h with h | h
  · exact key _ h
  · rcases key _ h with h₁ | h₁ | ⟨y, y', hy, hy1, hy', hy1'⟩
    · exact Or.inr (Or.inl h₁)
    · exact Or.inl h₁
    · exact Or.inr (Or.inr ⟨y', y, hy', hy1', hy, hy1⟩)

/-- Every literal of an accepted interaction of `W_K# + PatExt` is linked, as every literal of
the programme is required. -/
theorem mem_endpoints_of_literal_colouredProbe
    (hδ : (colouredProbe K).Accepted (fun _ => True) δ) {o : Occurrence}
    {a : Literal (Colour Symbol)} (ha : δ.literal (colouredProbe K).values o = some a) :
    o ∈ δ.endpoints := by
  obtain ⟨b, -, hb, -⟩ := Programme.literal_labels_of_values ha
  exact hδ.complete o b hb ⟨trivial, Or.inr trivial⟩

/-- Reachability keeps the caps that are not outer: their literals are linked only to each
other. -/
theorem origCap_of_reaches {A : Colour Symbol → Prop}
    (hδ : δ.Admissible (colouredProbe K).values A) {m z : ℕ} (hr : δ.Reaches m z)
    (hm : ∃ y, δ.instances[m]? = some (.inl y) ∧ y.2.1 0 = false) :
    ∃ y, δ.instances[z]? = some (.inl y) ∧ y.2.1 0 = false := by
  induction hr with
  | refl => exact hm
  | tail _ hadj ih =>
    obtain ⟨y, hy, hy0⟩ := ih
    obtain ⟨a, b, hl⟩ := AtOne.exists_linked_of_adjacent hadj
    rcases linked_colouredProbe_cases hδ hl with
      ⟨p, c, y', hp, -⟩ | ⟨p, c, y', -, -, hy', hy'0, -⟩ | ⟨y₁, y₂, -, -, hy₂, hy₂0⟩
    · dsimp only at hp
      rw [hy] at hp
      simp at hp
    · dsimp only at hy'
      rw [hy] at hy'
      simp only [Option.some.injEq, Sum.inl.injEq] at hy'
      subst hy'
      rw [hy0] at hy'0
      simp at hy'0
    · exact ⟨y₂, hy₂, hy₂0⟩

end Shape

/-! ## The shape of accepted interactions -/

section Iso

variable {δ : Interaction (ContextIndex (probe K) ⊕ Pattern Symbol)}

/-- **An accepted interaction of `W_K# + PatExt` with an instance of a pattern is a capping**
(P4(b)): it is isomorphic to the capping of a pattern by matching caps. The instances are a star
around one instance of a pattern: a cap has one literal, linked to exactly one other, and the
caps that are not outer are linked only to each other, so connectedness leaves none of them;
completeness links every literal of the pattern to a cap. -/
theorem exists_instanceIso_probeCapping (hδ : (colouredProbe K).Accepted (fun _ => True) δ)
    {x₀ : ℕ} {p₀ : Pattern Symbol} (hx₀ : δ.instances[x₀]? = some (.inr p₀)) :
    ∃ (q : Pattern Symbol) (κ : Fin q.clause.length → ProbeIndex K), CapsMatch q κ ∧
      Nonempty (InstanceIso δ (probeCapping q κ)) := by
  have hadm := hδ.admissible
  have hnd := hadm.disjoint
  obtain ⟨z₀, hz₀⟩ : ∃ z, δ.instances[0]? = some z := by
    cases h : δ.instances with
    | nil => exact absurd h hadm.nonempty
    | cons z _ => exact ⟨z, rfl⟩
  -- the hub: instance `0`, or the pattern linked to the cap at `0`
  obtain ⟨P, q, hP, h0⟩ : ∃ (P : ℕ) (q : Pattern Symbol), δ.instances[P]? = some (.inr q) ∧
      (0 = P ∨ ∃ y, δ.instances[0]? = some (.inl y) ∧ y.2.1 0 = true ∧
        ∃ k, δ.Linked ⟨P, k⟩ ⟨0, 0⟩) := by
    cases z₀ with
    | inr q => exact ⟨0, q, hz₀, Or.inl rfl⟩
    | inl y =>
      cases hb : y.2.1 0 with
      | false =>
        exfalso
        have hx₀lt : x₀ < δ.instances.length := (List.getElem?_eq_some_iff.1 hx₀).1
        obtain ⟨y', hy', -⟩ := origCap_of_reaches hadm (hadm.connected x₀ hx₀lt) ⟨y, hz₀, hb⟩
        rw [hx₀] at hy'
        simp at hy'
      | true =>
        have hlit := literal_colouredProbe_inl (δ := δ) hz₀
        obtain ⟨⟨n', k'⟩, hl⟩ := AtOne.exists_linked_of_mem_endpoints
          (mem_endpoints_of_literal_colouredProbe hδ hlit)
        rcases linked_colouredProbe_cases hadm hl with
          ⟨p, c, y', hp, -⟩ | ⟨p, c, y', hp, -⟩ | ⟨y₁, y₂, hy₁, hy₁0, -⟩
        · dsimp only at hp
          rw [hz₀] at hp
          simp at hp
        · exact ⟨n', p, hp, Or.inr ⟨y, hz₀, hb, k', hl.symm⟩⟩
        · dsimp only at hy₁
          rw [hz₀] at hy₁
          simp only [Option.some.injEq, Sum.inl.injEq] at hy₁
          subst hy₁
          rw [hb] at hy₁0
          simp at hy₁0
  -- every instance is the hub or an outer cap linked to it
  have key : ∀ x, δ.Reaches 0 x → x = P ∨
      ∃ y, δ.instances[x]? = some (.inl y) ∧ y.2.1 0 = true ∧ ∃ k, δ.Linked ⟨P, k⟩ ⟨x, 0⟩ := by
    intro x hr
    induction hr with
    | refl =>
      rcases h0 with h | h
      · exact Or.inl h
      · exact Or.inr h
    | @tail m z _ hadj ih =>
      obtain ⟨a, b, hl⟩ := AtOne.exists_linked_of_adjacent hadj
      rcases ih with hmP | ⟨y, hy, hy0, k₀, hl₀⟩
      · rw [hmP] at hl
        rcases linked_colouredProbe_cases hadm hl with
          ⟨p, c, y', -, -, hy', hy'0, hb0, -⟩ | ⟨p, c, y', -, -, hy', -⟩ | ⟨y₁, y₂, hy₁, -⟩
        · dsimp only at hy' hb0
          subst hb0
          exact Or.inr ⟨y', hy', hy'0, a, hl⟩
        · dsimp only at hy'
          rw [hP] at hy'
          simp at hy'
        · dsimp only at hy₁
          rw [hP] at hy₁
          simp at hy₁
      · rcases linked_colouredProbe_cases hadm hl with
          ⟨p, c, y', hp, -⟩ | ⟨p, c, y', -, -, -, -, ha0, -⟩ | ⟨y₁, y₂, hy₁, hy₁0, -⟩
        · dsimp only at hp
          rw [hy] at hp
          simp at hp
        · dsimp only at ha0
          subst ha0
          have := AtOne.eq_of_linked_of_linked hnd hl hl₀.symm
          simp only [Occurrence.mk.injEq] at this
          exact Or.inl this.1
        · dsimp only at hy₁
          rw [hy] at hy₁
          simp only [Option.some.injEq, Sum.inl.injEq] at hy₁
          subst hy₁
          rw [hy0] at hy₁0
          simp at hy₁0
  have hPn : P < δ.instances.length := (List.getElem?_eq_some_iff.1 hP).1
  have hcap : ∀ x < δ.instances.length, x ≠ P →
      ∃ y, δ.instances[x]? = some (.inl y) ∧ y.2.1 0 = true ∧ ∃ k, δ.Linked ⟨P, k⟩ ⟨x, 0⟩ := by
    intro x hx hxP
    rcases key x (hadm.connected x hx) with h | h
    · exact absurd h hxP
    · exact h
  -- a link at the hub joins a literal of `q` to an outer cap with its sign and symbol
  have hs : ∀ x k, δ.Linked ⟨P, k⟩ ⟨x, 0⟩ → ∃ y, δ.instances[x]? = some (.inl y) ∧
      y.2.1 0 = true ∧ ∃ b, q.clause[k]? = some (.literal b) ∧ y.1.1 = (b.sign, b.symbol) := by
    intro x k hl
    rcases linked_colouredProbe_cases hadm hl with
      ⟨p, b, y, hp, hb, hy, hy0, -, hyb⟩ | ⟨p, b, y, -, -, hy, -⟩ | ⟨y, y', hy, -⟩
    · dsimp only at hp hb hy
      rw [hP] at hp
      simp only [Option.some.injEq, Sum.inr.injEq] at hp
      subst hp
      exact ⟨y, hy, hy0, b, hb, hyb⟩
    · dsimp only at hy
      rw [hP] at hy
      simp at hy
    · dsimp only at hy
      rw [hP] at hy
      simp at hy
  -- every literal of the hub is linked to a cap
  have hc : ∀ k < q.clause.length,
      ∃ x < δ.instances.length, x ≠ P ∧ δ.Linked ⟨P, k⟩ ⟨x, 0⟩ := by
    intro k hk
    obtain ⟨b, hb⟩ := q.listOfLiterals_clause _ (List.getElem_mem hk)
    have hlit := literal_colouredProbe_inr (δ := δ) hP (k := k) (b := b)
      (by rw [List.getElem?_eq_getElem hk, hb])
    obtain ⟨⟨n', k'⟩, hl⟩ := AtOne.exists_linked_of_mem_endpoints
      (mem_endpoints_of_literal_colouredProbe hδ hlit)
    rcases linked_colouredProbe_cases hadm hl with
      ⟨p, c, y, -, -, hy, -, hk', -⟩ | ⟨p, c, y, -, -, hy, -⟩ | ⟨y, y', hy, -⟩
    · dsimp only at hy hk'
      subst hk'
      refine ⟨n', (List.getElem?_eq_some_iff.1 hy).1, fun h => ?_, hl⟩
      rw [h, hP] at hy
      simp at hy
    · dsimp only at hy
      rw [hP] at hy
      simp at hy
    · dsimp only at hy
      rw [hP] at hy
      simp at hy
  -- the cap linked to the literal `k` of the hub, and its index
  let xOf : ℕ → ℕ := fun k => Classical.epsilon fun x => δ.Linked ⟨P, k⟩ ⟨x, 0⟩
  have hxOf : ∀ k < q.clause.length, δ.Linked ⟨P, k⟩ ⟨xOf k, 0⟩ := fun k hk => by
    obtain ⟨x, -, -, hl⟩ := hc k hk
    exact Classical.epsilon_spec (⟨x, hl⟩ : ∃ x, δ.Linked ⟨P, k⟩ ⟨x, 0⟩)
  have hjOf : ∀ k : Fin q.clause.length, ∃ y, δ.instances[xOf k]? = some (.inl y) ∧
      y.2.1 0 = true ∧ ∃ b, q.clause[(k : ℕ)]? = some (.literal b) ∧
        y.1.1 = (b.sign, b.symbol) :=
    fun k => hs _ _ (hxOf k k.2)
  let yOf : Fin q.clause.length → ContextIndex (probe K) := fun k => Classical.choose (hjOf k)
  have hyOf : ∀ k : Fin q.clause.length, δ.instances[xOf k]? = some (.inl (yOf k)) ∧
      (yOf k).2.1 0 = true ∧
      ∃ b, q.clause[(k : ℕ)]? = some (.literal b) ∧ (yOf k).1.1 = (b.sign, b.symbol) :=
    fun k => Classical.choose_spec (hjOf k)
  let κ : Fin q.clause.length → ProbeIndex K := fun k => (yOf k).1
  have hκ : CapsMatch q κ := by
    intro k a ha
    obtain ⟨-, -, b, hb, hyb⟩ := hyOf k
    rw [ha] at hb
    obtain rfl : a = b := Item.literal.inj (Option.some.inj hb)
    exact hyb
  refine ⟨q, κ, hκ, ?_⟩
  let kOf : ℕ → ℕ := fun x => Classical.epsilon fun k => δ.Linked ⟨P, k⟩ ⟨x, 0⟩
  have hk : ∀ x < δ.instances.length, x ≠ P → δ.Linked ⟨P, kOf x⟩ ⟨x, 0⟩ := by
    intro x hx hxP
    obtain ⟨-, -, -, k, hl⟩ := hcap x hx hxP
    exact Classical.epsilon_spec (⟨k, hl⟩ : ∃ k, δ.Linked ⟨P, k⟩ ⟨x, 0⟩)
  have hkOf : ∀ x k, x < δ.instances.length → x ≠ P → δ.Linked ⟨P, k⟩ ⟨x, 0⟩ → kOf x = k := by
    intro x k hx hxP hl
    have := AtOne.eq_of_linked_of_linked hnd (hk x hx hxP).symm hl.symm
    simp only [Occurrence.mk.injEq] at this
    exact this.2
  have hlt : ∀ x < δ.instances.length, x ≠ P → kOf x < q.clause.length := by
    intro x hx hxP
    obtain ⟨-, -, -, b, hb, -⟩ := hs x _ (hk x hx hxP)
    exact (List.getElem?_eq_some_iff.1 hb).1
  have hxk : ∀ x < δ.instances.length, x ≠ P → xOf (kOf x) = x := by
    intro x hx hxP
    have := AtOne.eq_of_linked_of_linked hnd (hxOf _ (hlt x hx hxP)) (hk x hx hxP)
    simp only [Occurrence.mk.injEq] at this
    exact this.1
  let φ : Fin δ.instances.length → Fin (probeCapping q κ).instances.length :=
    fun x => ⟨if (x : ℕ) = P then 0 else kOf x + 1, by
      rw [probeCapping_length]
      split_ifs with h
      · omega
      · exact Nat.succ_lt_succ (hlt x x.2 h)⟩
  have hφ0 : ∀ x, (φ x : ℕ) = 0 ↔ (x : ℕ) = P := by
    intro x
    by_cases h : (x : ℕ) = P <;> simp [φ, h]
  have hφs : ∀ x j, (φ x : ℕ) = j + 1 ↔ (x : ℕ) ≠ P ∧ kOf x = j := by
    intro x j
    by_cases h : (x : ℕ) = P <;> simp [φ, h]
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hv := congrArg Fin.val hxy
    by_cases hx : (x : ℕ) = P
    · exact Fin.ext (hx.trans ((hφ0 y).1 (hv ▸ (hφ0 x).2 hx)).symm)
    · obtain ⟨-, hkx⟩ := (hφs x (kOf x)).1 (by simp [φ, hx])
      obtain ⟨hy, hky⟩ := (hφs y (kOf x)).1 (hv ▸ (by simp [φ, hx]))
      have := AtOne.eq_of_linked_of_linked hnd (hk x x.2 hx) (hky ▸ hk y y.2 hy)
      simp only [Occurrence.mk.injEq] at this
      exact Fin.ext this.1
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [probeCapping_length] at hy
    cases y with
    | zero => exact ⟨⟨P, hPn⟩, Fin.ext ((hφ0 _).2 rfl)⟩
    | succ j =>
      obtain ⟨x, hxn, hxP, hl⟩ := hc j (by omega)
      exact ⟨⟨x, hxn⟩, Fin.ext ((hφs _ j).2 ⟨hxP, hkOf x j hxn hxP hl⟩)⟩
  have hidx : ∀ x : Fin δ.instances.length,
      (probeCapping q κ).instances[(φ x : ℕ)]? = δ.instances[(x : ℕ)]? := by
    intro x
    by_cases hx : (x : ℕ) = P
    · rw [(hφ0 x).2 hx, hx, hP]
      rfl
    · rw [(hφs x (kOf x)).2 ⟨hx, rfl⟩, instances_probeCapping_succ q κ (hlt x x.2 hx)]
      obtain ⟨hyx, hyx0, -⟩ := hyOf ⟨kOf x, hlt x x.2 hx⟩
      simp only [hxk x x.2 hx] at hyx
      rw [hyx]
      exact congrArg (fun y => some (Sum.inl y)) (eq_outerCap hyx0).symm
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  refine ⟨⟨Equiv.ofBijective φ hbij, fun x => ?_, fun x y a b => ?_⟩⟩
  · show (probeCapping q κ).instances[φ x] = δ.instances[x]
    have := hidx x
    rw [List.getElem?_eq_getElem (φ x).2, List.getElem?_eq_getElem x.2] at this
    simpa using this
  · show δ.Linked _ _ ↔ (probeCapping q κ).Linked ⟨φ x, a⟩ ⟨φ y, b⟩
    -- an instance of a pattern is the hub
    have hhub : ∀ (z : Fin δ.instances.length) (p : Pattern Symbol),
        δ.instances[(z : ℕ)]? = some (.inr p) → (z : ℕ) = P ∧ p = q := by
      intro z p hz
      by_cases hzP : (z : ℕ) = P
      · refine ⟨hzP, ?_⟩
        rw [hzP, hP] at hz
        simp only [Option.some.injEq, Sum.inr.injEq] at hz
        exact hz.symm
      · obtain ⟨y', hy', -⟩ := hcap z z.2 hzP
        rw [hy'] at hz
        simp at hz
    constructor
    · intro h
      rcases linked_colouredProbe_cases hadm h with
        ⟨p, c, y', hp, hc', hy', -, hb0, -⟩ | ⟨p, c, y', hp, hc', hy', -, ha0, -⟩ |
          ⟨y₁, y₂, hy₁, hy₁0, -⟩
      · dsimp only at hp hc' hy' hb0
        subst hb0
        obtain ⟨hxP, hpq⟩ := hhub x p hp
        rw [hpq] at hc'
        have hyP : (y : ℕ) ≠ P := fun h' => by
          rw [h', hP] at hy'
          simp at hy'
        have hky := hkOf y a y.2 hyP (by rw [← hxP]; exact h)
        refine Or.inl ((mem_probeCapping_links q κ).2
          ⟨a, (List.getElem?_eq_some_iff.1 hc').1, ?_⟩)
        rw [(hφ0 x).2 hxP, (hφs y a).2 ⟨hyP, hky⟩]
      · dsimp only at hp hc' hy' ha0
        subst ha0
        obtain ⟨hyP, hpq⟩ := hhub y p hp
        rw [hpq] at hc'
        have hxP : (x : ℕ) ≠ P := fun h' => by
          rw [h', hP] at hy'
          simp at hy'
        have hkx := hkOf x b x.2 hxP (by rw [← hyP]; exact h.symm)
        refine Or.inr ((mem_probeCapping_links q κ).2
          ⟨b, (List.getElem?_eq_some_iff.1 hc').1, ?_⟩)
        rw [(hφ0 y).2 hyP, (hφs x b).2 ⟨hxP, hkx⟩]
      · dsimp only at hy₁
        by_cases hxP : (x : ℕ) = P
        · rw [hxP, hP] at hy₁
          simp at hy₁
        · obtain ⟨y'', hy'', hy''0, -⟩ := hcap x x.2 hxP
          rw [hy''] at hy₁
          simp only [Option.some.injEq, Sum.inl.injEq] at hy₁
          subst hy₁
          rw [hy''0] at hy₁0
          simp at hy₁0
    · rintro (h | h) <;> obtain ⟨j, -, hj⟩ := (mem_probeCapping_links q κ).1 h <;>
        simp only [Prod.mk.injEq, Occurrence.mk.injEq] at hj
      · obtain ⟨⟨hx, rfl⟩, hy, rfl⟩ := hj
        obtain ⟨hyp, hky⟩ := (hφs y a).1 hy
        rw [(hφ0 x).1 hx, ← hky]
        exact hk y y.2 hyp
      · obtain ⟨⟨hy, rfl⟩, hx, rfl⟩ := hj
        obtain ⟨hxp, hkx⟩ := (hφs x b).1 hx
        rw [(hφ0 y).1 hy, ← hkx]
        exact (hk x x.2 hxp).symm

/-- **Without a pattern** (P4(a)): if every instance of an accepted interaction of
`W_K# + PatExt` is a cap, its residual with any substitution has one item for each instance, the
marker of its cap. -/
theorem length_residualWith_of_caps (hδ : (colouredProbe K).Accepted (fun _ => True) δ)
    (hcaps : ∀ x < δ.instances.length, ∃ y, δ.instances[x]? = some (.inl y))
    (μ : ℕ → Term (Colour Symbol)) :
    ((colouredProbe K).residualWith δ μ).length = δ.instances.length := by
  have hperm : (δ.unlinked (colouredProbe K).values).Perm
      ((List.range δ.instances.length).map fun x => (⟨x, 1⟩ : Occurrence)) := by
    refine (List.perm_ext_iff_of_nodup Interaction.unlinked_nodup ?_).2 fun o => ?_
    · exact (List.nodup_range).map fun x x' h => by
        simp only [Occurrence.mk.injEq] at h
        exact h.1
    · rw [Interaction.mem_unlinked, Interaction.mem_occurrences_iff]
      simp only [List.mem_map, List.mem_range]
      obtain ⟨n, k⟩ := o
      simp only [Occurrence.mk.injEq]
      constructor
      · rintro ⟨⟨x, hx⟩, hn⟩
        obtain ⟨i, hi, hk⟩ := Interaction.item_eq_some.1 hx
        dsimp only at hi hk
        have hnlt : n < δ.instances.length := (List.getElem?_eq_some_iff.1 hi).1
        obtain ⟨y, hy⟩ := hcaps n hnlt
        rw [hy, Option.some.injEq] at hi
        subst hi
        rw [getElem?_values_colouredProbe_inl] at hk
        match k, hk with
        | 0, _ =>
          exact absurd (mem_endpoints_of_literal_colouredProbe hδ
            (literal_colouredProbe_inl hy)) hn
        | 1, _ => exact ⟨n, hnlt, rfl, rfl⟩
        | k + 2, hk => simp [capClause] at hk
      · rintro ⟨x, hx, rfl, rfl⟩
        obtain ⟨y, hy⟩ := hcaps x hx
        refine ⟨⟨_, Interaction.item_eq_some.2 ⟨_, hy, by
          rw [getElem?_values_colouredProbe_inl]
          rfl⟩⟩, fun h => ?_⟩
        have hlit : ∀ a, δ.literal (colouredProbe K).values ⟨x, 1⟩ ≠ some a := by
          intro a ha
          rcases literal_colouredProbe_cases ha with
            ⟨p, -, hp, -⟩ | ⟨-, -, h0, -⟩ | ⟨-, -, h0, -⟩
          · dsimp only at hp
            rw [hy] at hp
            simp at hp
          · simp at h0
          · simp at h0
        obtain ⟨l, hl, hxl⟩ := Interaction.mem_endpoints.1 h
        obtain ⟨a, b, ha, hb, -⟩ := hδ.admissible.complementary l hl
        rcases hxl with h' | h'
        · rw [← h'] at ha
          exact hlit a ha
        · rw [← h'] at hb
          exact hlit b hb
  rw [Programme.residualWith, (hperm.filterMap _).length_eq, List.length_filterMap_eq_countP,
    List.countP_eq_length.2 ?_, List.length_map, List.length_range]
  intro o ho
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
  obtain ⟨y, hy⟩ := hcaps x (List.mem_range.1 hx)
  simp [Programme.labelledAt, hy, getElem?_clauses_colouredProbe_inl, capClause]

/-- Without a pattern, the degree with caps of degree `1` is the number of instances. -/
theorem interactionDegree_of_caps
    (hcaps : ∀ x < δ.instances.length, ∃ y, δ.instances[x]? = some (.inl y))
    (n : Pattern Symbol → ℕ) :
    interactionDegree (Sum.elim (fun _ => 1) n) δ = δ.instances.length := by
  rw [interactionDegree]
  have h : ∀ z ∈ δ.instances, Sum.elim (fun _ => 1) n z = 1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨y, hy⟩ := hcaps x hx
    rw [List.getElem?_eq_getElem hx, Option.some.injEq] at hy
    rw [hy]
    rfl
  rw [List.map_congr_left h]
  simp

end Iso

/-! ## Classes, automorphisms and weights -/

section Classes

/-- An isomorphism between two cappings fixes every instance. -/
theorem instanceIso_probeCapping_apply {p p' : Pattern Symbol}
    {κ : Fin p.clause.length → ProbeIndex K} {κ' : Fin p'.clause.length → ProbeIndex K}
    (f : InstanceIso (probeCapping p κ) (probeCapping p' κ'))
    (x : Fin (probeCapping p κ).instances.length) : (f.toEquiv x : ℕ) = x := by
  have h0 : 0 < (probeCapping p κ).instances.length := by
    rw [probeCapping_length]
    omega
  have hf0 : (f.toEquiv ⟨0, h0⟩ : ℕ) = 0 := by
    have h := f.index_eq ⟨0, h0⟩
    have h' : (probeCapping p' κ').instances[(f.toEquiv ⟨0, h0⟩ : ℕ)]? = some (.inr p) := by
      rw [List.getElem?_eq_getElem (f.toEquiv ⟨0, h0⟩).2]
      simpa [probeCapping] using h
    generalize (f.toEquiv ⟨0, h0⟩ : ℕ) = y at h'
    cases y with
    | zero => rfl
    | succ j =>
      by_cases hj : j < p'.clause.length
      · rw [instances_probeCapping_succ p' κ' hj] at h'
        simp at h'
      · rw [instances_probeCapping_succ_of_le p' κ' (by omega)] at h'
        simp at h'
  obtain ⟨x, hx⟩ := x
  cases x with
  | zero => exact hf0
  | succ j =>
    show (f.toEquiv ⟨j + 1, hx⟩ : ℕ) = j + 1
    have hj : j < p.clause.length := by
      rw [probeCapping_length] at hx
      omega
    have hl : (probeCapping p κ).Linked ⟨(⟨0, h0⟩ : Fin _), j⟩ ⟨(⟨j + 1, hx⟩ : Fin _), 0⟩ :=
      Or.inl ((mem_probeCapping_links p κ).2 ⟨j, hj, rfl⟩)
    rcases (f.linked_iff _ _ _ _).1 hl with h | h <;>
      obtain ⟨j', -, hj'⟩ := (mem_probeCapping_links p' κ').1 h <;>
      simp only [Prod.mk.injEq, Occurrence.mk.injEq, hf0] at hj'
    · omega
    · omega

variable (p : Pattern Symbol) (κ : Fin p.clause.length → ProbeIndex K)

/-- **A capping has one automorphism** (P5): an automorphism fixes the instance of the pattern,
the only one, and each cap, by its link. -/
theorem autCard_probeCapping : InstanceIso.autCard (probeCapping p κ) = 1 :=
  InstanceIso.autCard_eq_one_iff.2 fun f n => Fin.ext (instanceIso_probeCapping_apply f n)

/-- **The weight of a capping** (P5), with caps of weight `1`: the weight of its pattern. -/
theorem groupoidWeight_probeCapping (v : Pattern Symbol → ℝ≥0∞) :
    groupoidWeight (Sum.elim (fun _ => 1) v) (probeCapping p κ) = v p := by
  rw [groupoidWeight, autCard_probeCapping, Nat.cast_one, div_one, interactionWeight]
  simp [probeCapping, List.map_ofFn, Function.comp_def]

end Classes

/-! ## The realisation -/

section Realisation

/-- Every position of the list of a pattern has a head, as the list is made of literals. -/
theorem isSome_head_clause (p : Pattern Symbol) (j : Fin p.clause.length) :
    (Item.head p.clause[(j : ℕ)]).isSome := by
  obtain ⟨b, hb⟩ := p.listOfLiterals_clause _ (List.getElem_mem j.2)
  rw [hb]
  rfl

/-- The caps of a pattern at its own literals: at `j`, the sign and the symbol of the literal at
`j`. -/
noncomputable def ownCaps (p : Pattern Symbol) (j : Fin p.clause.length) : ProbeIndex p.clause :=
  ⟨(Item.head p.clause[(j : ℕ)]).get (isSome_head_clause p j),
    ⟨p.clause[(j : ℕ)], List.getElem_mem j.2, (Option.some_get _).symm⟩⟩

/-- The own caps of a pattern match its literals. -/
theorem capsMatch_ownCaps (p : Pattern Symbol) : CapsMatch p (ownCaps p) := by
  intro j a ha
  have h₁ : Item.head p.clause[(j : ℕ)] = some (ownCaps p j).1 := (Option.some_get _).symm
  rw [List.getElem?_eq_getElem j.2, Option.some.injEq] at ha
  rw [ha] at h₁
  exact (Option.some.inj h₁).symm

/-- Matching caps are unique. -/
theorem eq_of_capsMatch {p : Pattern Symbol} {κ κ' : Fin p.clause.length → ProbeIndex K}
    (h : CapsMatch p κ) (h' : CapsMatch p κ') : κ = κ' := by
  funext j
  obtain ⟨b, hb⟩ := p.listOfLiterals_clause _ (List.getElem_mem j.2)
  have hb' : p.clause[(j : ℕ)]? = some (.literal b) := by rw [List.getElem?_eq_getElem j.2, hb]
  exact Subtype.ext ((h j b hb').trans (h' j b hb').symm)

/-- **The realisation by probes** (P6; Paper I, the proof of Theorem 6.20): with caps of weight
`1` and degree `1`, the coefficient of `(Pat_u + W_K)^cp_Sym` at `z^{n+k} M(K)`, for `K` the list
of a pattern `p` of degree `n` with `k` literals, is `û(p)`. By T2 it is the coefficient of
`W_K# + PatExt_û` at `M(K)` read over the colours, and the only class of degree `n + k` there is
that of the capping of `p` by its own caps: an interaction with no pattern has as many markers
in its residual as instances, `k`, and degree `k < n + k`; a capping of `q` with the residual of
`p` has `q.clause` a variant of `K` (P2) and the degree of `p`, so `q = p`. -/
theorem gradedWeightedExecution_probe [DecidableEq Symbol] (u : Pattern Symbol → ℝ≥0∞)
    (p : Pattern Symbol) :
    gradedWeightedExecution ((probe p.clause).union (Pattern.programme Symbol))
        (Sum.elim (fun _ => 1) u) (Sum.elim (fun _ => 1) Pattern.degree) (fun _ => True)
        (p.degree + p.clause.length) (markerClause p.clause) = Pattern.transform u p := by
  rw [gradedWeightedExecution_union_transform]
  have hacc := accepted_probeCapping p (ownCaps p) (capsMatch_ownCaps p)
  let c₀ := ProgrammeExecution.mk (colouredProbe p.clause) (fun _ => True) _ hacc
  have hc₀ : LabelledClause.Variant (ProgrammeExecution.residual _ _ c₀)
        (origClause (markerClause p.clause)) ∧
      classDegree _ _ (Sum.elim (fun _ => 1) Pattern.degree) c₀ = p.degree + p.clause.length :=
    ⟨(ProgrammeExecution.residual_mk _ _ _ hacc).symm.trans
        (residual_probeCapping_variant p _ (capsMatch_ownCaps p)),
      (classDegree_mk_of_accepted _ _ _ hacc).trans
        (interactionDegree_probeCapping p _ _ fun _ => rfl)⟩
  have huniq : ∀ c : ProgrammeExecution (colouredProbe p.clause) (fun _ => True),
      LabelledClause.Variant (ProgrammeExecution.residual _ _ c)
        (origClause (markerClause p.clause)) →
      classDegree _ _ (Sum.elim (fun _ => 1) Pattern.degree) c = p.degree + p.clause.length →
      c = c₀ := by
    intro c hres hdeg
    have hδ := ProgrammeExecution.rep_accepted _ _ c
    have hdeg' : interactionDegree (Sum.elim (fun _ => 1) Pattern.degree)
        (ProgrammeExecution.rep _ _ c) = p.degree + p.clause.length := hdeg
    by_cases hhub : ∃ (x : ℕ) (p₀ : Pattern Symbol),
        (ProgrammeExecution.rep _ _ c).instances[x]? = some (Sum.inr p₀)
    · obtain ⟨x₀, p₀, hx₀⟩ := hhub
      obtain ⟨q, κ, hκ, ⟨f⟩⟩ := exists_instanceIso_probeCapping hδ hx₀
      have hδL := linksAtInstances_of_admissible hδ.admissible
      have hcapL := linksAtInstances_probeCapping q κ
      have h₁ : LabelledClause.Variant (origClause (markerClause q.clause))
          (origClause (markerClause p.clause)) :=
        (residual_probeCapping_variant q κ hκ).symm.trans
          ((Programme.residual_variant (f.toIso hδL hcapL) hδ.solvable).symm.trans hres)
      have hqp : Clause.Variant q.clause p.clause :=
        (markerClause_variant_iff q.listOfLiterals_clause p.listOfLiterals_clause).1
          (variant_of_origClause h₁)
      have hdq : q.degree + q.clause.length = p.degree + p.clause.length := by
        rw [← interactionDegree_probeCapping q κ (fun _ => 1) (fun _ => rfl),
          interactionDegree_eq f]
        exact hdeg'
      have hlen : q.clause.length = p.clause.length := hqp.length_eq
      have hq : q = p := Pattern.ext (by omega) (calc
        q.config = Configuration.mk q.clause := (Configuration.mk_out _).symm
        _ = Configuration.mk p.clause := mk_eq_mk_of_clauseVariant hqp
        _ = p.config := Configuration.mk_out _)
      subst hq
      obtain rfl : κ = ownCaps q := eq_of_capsMatch hκ (capsMatch_ownCaps q)
      rw [← ProgrammeExecution.mk_rep _ _ c]
      exact (ProgrammeExecution.mk_eq_mk _ _).2 ⟨f.toIso hδL hcapL⟩
    · exfalso
      have hcaps : ∀ x < (ProgrammeExecution.rep _ _ c).instances.length,
          ∃ y, (ProgrammeExecution.rep _ _ c).instances[x]? = some (.inl y) := by
        intro x hx
        obtain ⟨z, hz⟩ : ∃ z, (ProgrammeExecution.rep _ _ c).instances[x]? = some z :=
          ⟨_, List.getElem?_eq_getElem hx⟩
        cases z with
        | inl y => exact ⟨y, hz⟩
        | inr p₀ => exact absurd ⟨x, p₀, hz⟩ hhub
      have hlen₁ := length_residualWith_of_caps hδ hcaps
        ((Interaction.unifier (colouredProbe p.clause).values
          (ProgrammeExecution.rep _ _ c)).getD Term.var)
      have hlen₂ : (ProgrammeExecution.residual _ _ c).length = p.clause.length := by
        have := hres.values.length_eq
        simpa [LabelledClause.values, origClause, markerClause] using this
      have hdeg₂ := interactionDegree_of_caps hcaps Pattern.degree
      have h1 := p.one_le_degree
      have hlen₃ : (ProgrammeExecution.residual _ _ c).length =
          (ProgrammeExecution.rep _ _ c).instances.length := hlen₁
      omega
  unfold gradedWeightedExecution
  rw [tsum_eq_single ⟨c₀, hc₀⟩ fun x hx => absurd (Subtype.ext (huniq x.1 x.2.1 x.2.2)) hx]
  show groupoidWeight _ (ProgrammeExecution.rep _ _ c₀) = _
  rw [groupoidWeight_rep_mk, groupoidWeight_probeCapping]

/-- The labels of a residual of `W_K + Pat` are literals or the markers of heads. -/
theorem label_cases_residual [DecidableEq Symbol] (δ : Interaction (ProbeIndex K ⊕ Pattern Symbol))
    {l : LabelledItem Symbol} (hl : l ∈ ((probe K).union (Pattern.programme Symbol)).residual δ) :
    (∃ a, l.label = .literal a) ∨ MarkerLabelled l := by
  obtain ⟨i, hi⟩ := Programme.label_mem_of_mem_residualWith hl
  rw [Programme.union_labels] at hi
  cases i with
  | inl q =>
    rw [Sum.elim_inl, labels_probe] at hi
    simp only [capClause, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨_, _, h⟩
  | inr p =>
    rw [Sum.elim_inr] at hi
    have hp : (Pattern.programme Symbol).labels p = p.clause :=
      congrFun (AtOne.closedEmbed_labels (Pattern.clause (Symbol := Symbol))) p
    rw [hp] at hi
    obtain ⟨a, ha⟩ := p.listOfLiterals_clause _ hi
    exact Or.inl ⟨a, ha⟩

/-- **The realisation by probes at labelled configurations** (P6): the same coefficient at the
labelled configuration of `M(K)`, as a residual with that labelled configuration is a variant of
`M(K)` (P2). -/
theorem configurationGradedWeightedExecution_probe [DecidableEq Symbol]
    (u : Pattern Symbol → ℝ≥0∞) (p : Pattern Symbol) :
    configurationGradedWeightedExecution ((probe p.clause).union (Pattern.programme Symbol))
        (Sum.elim (fun _ => 1) u) (Sum.elim (fun _ => 1) Pattern.degree) (fun _ => True)
        (p.degree + p.clause.length) (LabelledClause.configuration (markerClause p.clause)) =
      Pattern.transform u p := by
  have hpred : ∀ c : ProgrammeExecution ((probe p.clause).union (Pattern.programme Symbol))
      (fun _ => True), LabelledClause.configuration (ProgrammeExecution.residual _ _ c) =
        LabelledClause.configuration (markerClause p.clause) ↔
      LabelledClause.Variant (ProgrammeExecution.residual _ _ c) (markerClause p.clause) :=
    fun c => ⟨fun h => variant_of_configuration_eq (fun l hl => label_cases_residual _ hl)
      (fun l hl => markerLabelled_of_mem_markerClause p.listOfLiterals_clause hl) h,
      LabelledClause.configuration_eq_of_variant⟩
  rw [← gradedWeightedExecution_probe u p]
  unfold configurationGradedWeightedExecution gradedWeightedExecution
  exact (Equiv.subtypeEquivRight fun c => and_congr_left fun _ => hpred c).tsum_eq
    (fun c => groupoidWeight (Sum.elim (fun _ => 1) u) (ProgrammeExecution.rep _ _ c.1))

end Realisation

end Contraction
