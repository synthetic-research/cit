import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntaxMathlib.Width.MatchingComponents
import TranscendentalSyntaxMathlib.Width.WordMatchings

/-!
# Route flows of a one-symbol programme

Proposition "Route flows"(3) (RES-130) of Paper IV (Resources), Section 7.9 ("Two positions per
index"): let `P` be a one-symbol programme on `R`; then `P` satisfies (H) on `R` exactly when the
flow of every word that is a route is defined and the flow of every closed route closes. When every
negative position is a partner of every positive one, every word is a closed route, and this says
that the flow of every word is defined and closes. The bullets below name both theorems.

A **one-symbol programme on `R`** (`OneSymbol`) is a programme whose clauses may carry any items,
in which each index with a position on `R` has exactly two, the negative literal `b⁻(t_i)` and the
positive literal `b⁺(t'_i)` of one symbol `b` in `R`, the same for all indices; `E i = (t_i, t'_i)`
is the flow of the index `i`. The proof is direct, without Proposition 7.4 "Low cycle rank"
(RES-074) of Paper IV at main 1bc4e5e9, from which the placed proof derives (3):

* **Renumbering positions** (`OneSymbol.isMatching_toTwo`, `OneSymbol.equations_toTwo`,
  `OneSymbol.isMatching_fromTwo`, `OneSymbol.equations_fromTwo`): moving the negative position of
  each index to `0` and the positive one to `1`, with the core's `movePositions`, turns the
  matchings of `P` on `R` into matchings of the core's two-literal `programme` of the flows `E`,
  with the same equations, and back, for matchings whose instances have positions on `R`.
* **Every connected matching is a path or a cycle**: a connected matching of `P` with a link has
  only instances with positions on `R` (`hasPosition_of_connected`); moved to the core's
  `programme`, it has an order (the core's `order_exists`), and it is the path of a route or the
  matching of a closed route (`Width/WordMatchings.lean`).
* **(3), first sentence: (H) on the routes** (`OneSymbol.satisfiesH_iff_routes`): with no
  hypothesis on partners, `P` satisfies (H) on `R` exactly when the flow of every word that is a
  route, each of its indices followed by a partner, is defined and the flow of every closed route
  is defined and closes. (H) needs only the connected matchings (`satisfiesH_iff_connected`).
* **(3), second sentence** (`OneSymbol.satisfiesH_iff_words`): when every negative position is a
  partner of every positive one (`OneSymbol.partners_iff`), every word is a closed route. And the
  flow of every word is defined and closes exactly when `P` satisfies (H) on `R` *and* every
  negative position is a partner of every positive one (`OneSymbol.satisfiesH_and_partners_iff`).
* **The core's two-literal programmes** are one-symbol programmes on any set of symbols that holds
  their symbol (`oneSymbol_flowsOn`), every index having a position, so both equivalences read on
  all words (`satisfiesH_flowsOn_iff_words`, `satisfiesH_and_partners_flowsOn_iff`).

Uses, from the core: `Interaction` with `literal`, `item`, `argument`, `equations`, `Solvable`,
`endpoints`, `Adjacent`, `Reaches`, `Reaches.symm`, `Reaches.trans`, `literal_eq_some`,
`item_eq_some`, `movePositions`, `moveOccurrence`, `moveOccurrence_of_some`,
`moveOccurrence_inst`, `endpoints_movePositions`, `reaches_movePositions_iff`; `Item.literal?`;
`Literal.Complementary`; `ResourceInteraction.programme`, `Flow.clause`, `Edge`, `order_exists`.
From Lean's library and Mathlib: `List.Nodup.map_on`, `List.filterMap_congr`. From this package:
`Width/Matchings.lean` (`IsMatching`, `Connected`, `SatisfiesH`, `admissible_iff`),
`Width/MatchingComponents.lean` (`satisfiesH_iff_connected`), `Width/WordMatchings.lean`
(`flowsOn`, `wordMatching`, `admissible_wordMatching`, `path_solvable_iff`, `cycle_solvable_iff`,
`exists_word_of_order`, `isRoute_of_order`, `isClosedRoute_of_order`,
`solvable_iff_of_order_path`, `solvable_iff_of_order_cycle`, `complementary_of_partners`),
`Width/ProgrammeWords.lean` (`pathOfWord`, `Partners`, `IsRoute`, `IsClosedRoute`,
`isClosedRoute_of_flowCloses`), `Width/ClosingRotation.lean` (`FlowCloses`, `flowCloses_iff`) and
`Width/SharedValues.lean` (`FlowOf`, `exists_flowOf_of_realizes`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Positions on a set of symbols -/

/-- The literal of the clause `P i` at the position `k`, if it holds one. -/
def literalAt (P : ι → Clause Symbol) (i : ι) (k : Nat) : Option (Literal Symbol) :=
  ((P i)[k]?).bind Item.literal?

/-- The argument of the literal at the position `k` of the clause `P i`, or the variable `0` when
the position holds no literal. -/
def argAt (P : ι → Clause Symbol) (i : ι) (k : Nat) : Term Symbol :=
  ((literalAt P i k).map Literal.arg).getD (.var 0)

/-- A position that holds a literal lies within the clause. -/
theorem lt_length_of_literalAt {P : ι → Clause Symbol} {i : ι} {k : Nat} {a : Literal Symbol}
    (h : literalAt P i k = some a) : k < (P i).length := by
  unfold literalAt at h
  cases hk : (P i)[k]? with
  | none =>
    rw [hk] at h
    cases h
  | some it => exact (List.getElem?_eq_some_iff.mp hk).1

theorem literal_eq_literalAt {P : ι → Clause Symbol} {δ : TranscendentalSyntax.Interaction ι}
    {o : Occurrence} {i : ι} (h : δ.instances[o.inst]? = some i) :
    δ.literal P o = literalAt P i o.pos := by
  simp [Interaction.literal, Interaction.item, h, literalAt]

theorem exists_of_literal_eq_some {P : ι → Clause Symbol} {δ : TranscendentalSyntax.Interaction ι}
    {o : Occurrence} {a : Literal Symbol} (h : δ.literal P o = some a) :
    ∃ i, δ.instances[o.inst]? = some i ∧ literalAt P i o.pos = some a := by
  obtain ⟨i, hi, -⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp h)
  exact ⟨i, hi, by rw [← literal_eq_literalAt hi]; exact h⟩

/-- `k` is a **position on `R`** of the index `i`: the clause `P i` holds at `k` a literal whose
symbol is in `R`. -/
def PositionOn (P : ι → Clause Symbol) (R : Symbol → Prop) (i : ι) (k : Nat) : Prop :=
  ∃ a, literalAt P i k = some a ∧ R a.symbol

/-- The index `i` **has a position on `R`**. -/
def HasPosition (P : ι → Clause Symbol) (R : Symbol → Prop) (i : ι) : Prop :=
  ∃ k, PositionOn P R i k

/-- **A one-symbol programme on `R`** (being placed in Paper IV (Resources) Section 7.9, "Two
positions per index", before Proposition "Route flows"): each index with a position on `R` has
exactly two, the negative literal `b⁻(t_i)` at `negAt i` and the positive literal `b⁺(t'_i)` at
`posAt i`, of one symbol `b` in `R`, the same for all indices. `E i = (t_i, t'_i)` is the flow of
the index `i`, read from its negative position to its positive one; at the indices without a
position on `R` it is not used. -/
structure OneSymbol (P : ι → Clause Symbol) (R : Symbol → Prop) (b : Symbol)
    (E : ι → Term Symbol × Term Symbol) (negAt posAt : ι → Nat) : Prop where
  /-- The symbol is in `R`. -/
  mem : R b
  /-- The negative position. -/
  neg : ∀ i, HasPosition P R i → literalAt P i (negAt i) = some ⟨.neg, b, (E i).1⟩
  /-- The positive position. -/
  pos : ∀ i, HasPosition P R i → literalAt P i (posAt i) = some ⟨.pos, b, (E i).2⟩
  /-- No other position on `R`. -/
  only : ∀ i k, PositionOn P R i k → k = negAt i ∨ k = posAt i

/-- Positions of `P` moved to those of the core's two-literal `programme`: the negative position
to `0`, any other to `1`. -/
def toTwo (negAt : ι → Nat) (i : ι) (k : Nat) : Nat :=
  if k = negAt i then 0 else 1

/-- Positions of the core's two-literal `programme` moved to those of `P`: `0` to the negative
position, any other to the positive one. -/
def fromTwo (negAt posAt : ι → Nat) (i : ι) (k : Nat) : Nat :=
  if k = 0 then negAt i else posAt i

theorem literalAt_flowsOn_zero (b : Symbol) (E : ι → Term Symbol × Term Symbol) (i : ι) :
    literalAt (programme (flowsOn b E)) i 0 = some ⟨.neg, b, (E i).1⟩ := rfl

theorem literalAt_flowsOn_one (b : Symbol) (E : ι → Term Symbol × Term Symbol) (i : ι) :
    literalAt (programme (flowsOn b E)) i 1 = some ⟨.pos, b, (E i).2⟩ := rfl

theorem literalAt_flowsOn_eq_some {b : Symbol} {E : ι → Term Symbol × Term Symbol} {i : ι}
    {k : Nat} {a : Literal Symbol} (h : literalAt (programme (flowsOn b E)) i k = some a) :
    (k = 0 ∧ a = ⟨.neg, b, (E i).1⟩) ∨ (k = 1 ∧ a = ⟨.pos, b, (E i).2⟩) := by
  rcases k with _ | _ | k
  · rw [literalAt_flowsOn_zero] at h
    exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [literalAt_flowsOn_one] at h
    exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
  · simp [literalAt, programme, Flow.clause] at h

section OneSymbol

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

theorem OneSymbol.negAt_ne_posAt (hP : OneSymbol P R b E negAt posAt) {i : ι}
    (hi : HasPosition P R i) : negAt i ≠ posAt i := by
  intro h
  have h₁ := hP.neg i hi
  rw [h, hP.pos i hi] at h₁
  simp at h₁

/-- **Partners** (being placed in Paper IV Section 7.9): the positive position of `i` is a partner
of the negative position of `i'`, their literals being complementary, exactly when
`Partners E i i'`. -/
theorem OneSymbol.partners_iff (hP : OneSymbol P R b E negAt posAt) {i i' : ι}
    (hi : HasPosition P R i) (hi' : HasPosition P R i') :
    Partners E i i' ↔ ∃ a a', literalAt P i (posAt i) = some a ∧
      literalAt P i' (negAt i') = some a' ∧ a.Complementary a' := by
  constructor
  · intro h
    exact ⟨_, _, hP.pos i hi, hP.neg i' hi', complementary_of_partners h⟩
  · rintro ⟨a, a', ha, ha', -, -, ρ, τ, he⟩
    rw [hP.pos i hi] at ha
    rw [hP.neg i' hi'] at ha'
    cases ha
    cases ha'
    exact ⟨_, ⟨ρ, rfl⟩, ⟨τ, he.symm⟩⟩

/-- The literals at the positions on `R` are those of the symbol `b`. -/
theorem OneSymbol.symbol_of_positionOn (hP : OneSymbol P R b E negAt posAt) {i : ι} {k : Nat}
    {c : Literal Symbol} (h : PositionOn P R i k) (hc : literalAt P i k = some c) :
    c.symbol = b := by
  have hi : HasPosition P R i := ⟨k, h⟩
  rcases hP.only i k h with rfl | rfl
  · rw [hP.neg i hi] at hc
    cases hc
    rfl
  · rw [hP.pos i hi] at hc
    cases hc
    rfl

theorem OneSymbol.literalAt_toTwo (hP : OneSymbol P R b E negAt posAt) {i : ι} {k : Nat}
    (h : PositionOn P R i k) :
    literalAt (programme (flowsOn b E)) i (toTwo negAt i k) = literalAt P i k := by
  have hi : HasPosition P R i := ⟨k, h⟩
  rcases hP.only i k h with rfl | rfl
  · rw [toTwo, ite_eq_left rfl, literalAt_flowsOn_zero, hP.neg i hi]
  · rw [toTwo, ite_eq_right (hP.negAt_ne_posAt hi).symm, literalAt_flowsOn_one, hP.pos i hi]

theorem OneSymbol.literalAt_fromTwo (hP : OneSymbol P R b E negAt posAt) {i : ι} {k : Nat}
    {a : Literal Symbol} (hi : HasPosition P R i)
    (h : literalAt (programme (flowsOn b E)) i k = some a) :
    literalAt P i (fromTwo negAt posAt i k) = some a := by
  rcases literalAt_flowsOn_eq_some h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [fromTwo, ite_eq_left rfl, hP.neg i hi]
  · rw [fromTwo, ite_eq_right Nat.one_ne_zero, hP.pos i hi]

/-! ## Renumbering positions -/

/-- The ends of the links of a matching of `P` on `R` are at instances, at positions on `R`. -/
theorem IsMatching.positionOn {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ)
    {l : Link} (hl : l ∈ Γ.links) :
    (∃ i, Γ.instances[l.1.inst]? = some i ∧ PositionOn P R i l.1.pos) ∧
      ∃ i, Γ.instances[l.2.inst]? = some i ∧ PositionOn P R i l.2.pos := by
  obtain ⟨a, a', ha, ha', hR, -, hs, -⟩ := hΓ.partners l hl
  obtain ⟨i, hi, hai⟩ := exists_of_literal_eq_some ha
  obtain ⟨i', hi', hai'⟩ := exists_of_literal_eq_some ha'
  exact ⟨⟨i, hi, a, hai, hR⟩, ⟨i', hi', a', hai', hs ▸ hR⟩⟩

theorem IsMatching.positionOn_of_mem_endpoints {Γ : TranscendentalSyntax.Interaction ι}
    (hΓ : IsMatching P R Γ) {o : Occurrence} (ho : o ∈ Γ.endpoints) :
    ∃ i, Γ.instances[o.inst]? = some i ∧ PositionOn P R i o.pos := by
  simp only [Interaction.endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at ho
  obtain ⟨l, hl, rfl | rfl⟩ := ho
  · exact (hΓ.positionOn hl).1
  · exact (hΓ.positionOn hl).2

theorem OneSymbol.literal_toTwo (hP : OneSymbol P R b E negAt posAt)
    {Γ : TranscendentalSyntax.Interaction ι} {o : Occurrence} {i : ι}
    (hi : Γ.instances[o.inst]? = some i) (h : PositionOn P R i o.pos) :
    (Γ.movePositions (toTwo negAt)).literal (programme (flowsOn b E))
      (Γ.moveOccurrence (toTwo negAt) o) = Γ.literal P o := by
  rw [Interaction.moveOccurrence_of_some hi, literal_eq_literalAt (i := i) hi,
    literal_eq_literalAt (i := i) (by simpa using hi)]
  exact hP.literalAt_toTwo h

theorem OneSymbol.argument_toTwo (hP : OneSymbol P R b E negAt posAt)
    {Γ : TranscendentalSyntax.Interaction ι} {o : Occurrence} {i : ι}
    (hi : Γ.instances[o.inst]? = some i) (h : PositionOn P R i o.pos) :
    (Γ.movePositions (toTwo negAt)).argument (programme (flowsOn b E))
      (Γ.moveOccurrence (toTwo negAt) o) = Γ.argument P o := by
  simp only [Interaction.argument, hP.literal_toTwo hi h, Interaction.moveOccurrence_inst]

/-- **Renumbering positions, from `P` to the core's `programme`**: a matching of `P` on `R` moved
to the positions `0` and `1` is a matching of the two-literal programme of the flows `E`, on any
set of symbols that holds `b`. -/
theorem OneSymbol.isMatching_toTwo (hP : OneSymbol P R b E negAt posAt) {A : Symbol → Prop}
    (hA : A b) {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) :
    IsMatching (programme (flowsOn b E)) A (Γ.movePositions (toTwo negAt)) := by
  constructor
  · intro l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨⟨i, hi, hpi⟩, ⟨i', hi', hpi'⟩⟩ := hΓ.positionOn hl
    obtain ⟨a, a', ha, ha', -, hc⟩ := hΓ.partners l hl
    refine ⟨a, a', by rw [hP.literal_toTwo hi hpi, ha], by rw [hP.literal_toTwo hi' hpi', ha'],
      ?_, hc⟩
    rw [literal_eq_literalAt hi] at ha
    rw [hP.symbol_of_positionOn hpi ha]
    exact hA
  · rw [Interaction.endpoints_movePositions]
    refine List.Nodup.map_on (fun o ho o' ho' he => ?_) hΓ.disjoint
    obtain ⟨i, hi, hpi⟩ := hΓ.positionOn_of_mem_endpoints ho
    obtain ⟨i', hi', hpi'⟩ := hΓ.positionOn_of_mem_endpoints ho'
    have hinst := congrArg Occurrence.inst he
    simp only [Interaction.moveOccurrence_inst] at hinst
    rw [hinst, hi'] at hi
    cases hi
    rw [Interaction.moveOccurrence_of_some (by rw [hinst]; exact hi'),
      Interaction.moveOccurrence_of_some hi'] at he
    have hpos := congrArg Occurrence.pos he
    simp only at hpos
    have hne := hP.negAt_ne_posAt ⟨_, hpi⟩
    have hk : o.pos = o'.pos := by
      unfold toTwo at hpos
      rcases hP.only i o.pos hpi with h | h <;> rcases hP.only i o'.pos hpi' with h' | h'
      · rw [h, h']
      · rw [h, h', ite_eq_left rfl, ite_eq_right hne.symm] at hpos
        exact absurd hpos Nat.zero_ne_one
      · rw [h, h', ite_eq_right hne.symm, ite_eq_left rfl] at hpos
        exact absurd hpos Nat.one_ne_zero
      · rw [h, h']
    cases o
    cases o'
    simp_all

/-- **Renumbering positions keeps the equations.** -/
theorem OneSymbol.equations_toTwo (hP : OneSymbol P R b E negAt posAt)
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) :
    (Γ.movePositions (toTwo negAt)).equations (programme (flowsOn b E)) = Γ.equations P := by
  unfold Interaction.equations
  rw [Interaction.movePositions_links, List.filterMap_map]
  refine List.filterMap_congr rfl fun l hl => ?_
  obtain ⟨⟨i, hi, hpi⟩, ⟨i', hi', hpi'⟩⟩ := hΓ.positionOn hl
  simp only [Function.comp_apply, hP.argument_toTwo hi hpi, hP.argument_toTwo hi' hpi']

theorem OneSymbol.literal_fromTwo (hP : OneSymbol P R b E negAt posAt)
    {Γ : TranscendentalSyntax.Interaction ι}
    (hpos : ∀ (n : Nat) i, Γ.instances[n]? = some i → HasPosition P R i) {o : Occurrence}
    {a : Literal Symbol} (h : Γ.literal (programme (flowsOn b E)) o = some a) :
    (Γ.movePositions (fromTwo negAt posAt)).literal P
      (Γ.moveOccurrence (fromTwo negAt posAt) o) = some a := by
  obtain ⟨i, hi, ha⟩ := exists_of_literal_eq_some h
  rw [Interaction.moveOccurrence_of_some hi, literal_eq_literalAt (i := i) (by simpa using hi)]
  exact hP.literalAt_fromTwo (hpos _ _ hi) ha

/-- **Renumbering positions, from the core's `programme` to `P`**: a matching of the two-literal
programme of the flows `E` whose instances have positions on `R`, moved to the positions of `P`,
is a matching of `P` on `R`. -/
theorem OneSymbol.isMatching_fromTwo (hP : OneSymbol P R b E negAt posAt) {A : Symbol → Prop}
    {Γ : TranscendentalSyntax.Interaction ι}
    (hpos : ∀ (n : Nat) i, Γ.instances[n]? = some i → HasPosition P R i)
    (hΓ : IsMatching (programme (flowsOn b E)) A Γ) :
    IsMatching P R (Γ.movePositions (fromTwo negAt posAt)) := by
  constructor
  · intro l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨a, a', ha, ha', -, hc⟩ := hΓ.partners l hl
    refine ⟨a, a', hP.literal_fromTwo hpos ha, hP.literal_fromTwo hpos ha', ?_, hc⟩
    obtain ⟨i, -, hai⟩ := exists_of_literal_eq_some ha
    rcases literalAt_flowsOn_eq_some hai with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hP.mem
  · rw [Interaction.endpoints_movePositions]
    refine List.Nodup.map_on (fun o ho o' ho' he => ?_) hΓ.disjoint
    have hlit : ∀ o ∈ Γ.endpoints,
        ∃ i, Γ.instances[o.inst]? = some i ∧ (o.pos = 0 ∨ o.pos = 1) := by
      intro o ho
      simp only [Interaction.endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      obtain ⟨l, hl, hol⟩ := ho
      obtain ⟨a, a', ha, ha', -⟩ := hΓ.partners l hl
      have ho' : ∃ c, Γ.literal (programme (flowsOn b E)) o = some c := by
        rcases hol with rfl | rfl
        · exact ⟨a, ha⟩
        · exact ⟨a', ha'⟩
      obtain ⟨c, hc⟩ := ho'
      obtain ⟨i, hi, hci⟩ := exists_of_literal_eq_some hc
      rcases literalAt_flowsOn_eq_some hci with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨i, hi, Or.inl h⟩
      · exact ⟨i, hi, Or.inr h⟩
    obtain ⟨i, hi, hk⟩ := hlit o ho
    obtain ⟨i', hi', hk'⟩ := hlit o' ho'
    have hinst := congrArg Occurrence.inst he
    simp only [Interaction.moveOccurrence_inst] at hinst
    rw [hinst, hi'] at hi
    cases hi
    rw [Interaction.moveOccurrence_of_some (by rw [hinst]; exact hi'),
      Interaction.moveOccurrence_of_some hi'] at he
    have hpos' := congrArg Occurrence.pos he
    simp only at hpos'
    have hne := hP.negAt_ne_posAt (hpos _ _ hi')
    have hk₀ : o.pos = o'.pos := by
      unfold fromTwo at hpos'
      rcases hk with h | h <;> rcases hk' with h' | h'
      · rw [h, h']
      · rw [h, h', ite_eq_left rfl, ite_eq_right Nat.one_ne_zero] at hpos'
        exact absurd hpos' hne
      · rw [h, h', ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hpos'
        exact absurd hpos'.symm hne
      · rw [h, h']
    cases o
    cases o'
    simp_all

theorem OneSymbol.argument_fromTwo (hP : OneSymbol P R b E negAt posAt)
    {Γ : TranscendentalSyntax.Interaction ι}
    (hpos : ∀ (n : Nat) i, Γ.instances[n]? = some i → HasPosition P R i) {o : Occurrence}
    {a : Literal Symbol} (h : Γ.literal (programme (flowsOn b E)) o = some a) :
    (Γ.movePositions (fromTwo negAt posAt)).argument P
      (Γ.moveOccurrence (fromTwo negAt posAt) o) = Γ.argument (programme (flowsOn b E)) o := by
  simp only [Interaction.argument, hP.literal_fromTwo hpos h, h, Interaction.moveOccurrence_inst]

/-- **Renumbering positions back keeps the equations.** -/
theorem OneSymbol.equations_fromTwo (hP : OneSymbol P R b E negAt posAt) {A : Symbol → Prop}
    {Γ : TranscendentalSyntax.Interaction ι}
    (hpos : ∀ (n : Nat) i, Γ.instances[n]? = some i → HasPosition P R i)
    (hΓ : IsMatching (programme (flowsOn b E)) A Γ) :
    (Γ.movePositions (fromTwo negAt posAt)).equations P =
      Γ.equations (programme (flowsOn b E)) := by
  unfold Interaction.equations
  rw [Interaction.movePositions_links, List.filterMap_map]
  refine List.filterMap_congr rfl fun l hl => ?_
  obtain ⟨a, a', ha, ha', -⟩ := hΓ.partners l hl
  simp only [Function.comp_apply, hP.argument_fromTwo hpos ha, hP.argument_fromTwo hpos ha']

/-! ## Every connected matching is a path or a cycle -/

theorem touched_of_reaches {Γ : TranscendentalSyntax.Interaction ι} {n m : Nat}
    (h : Γ.Reaches n m) (hm : ∃ l ∈ Γ.links, l.1.inst = m ∨ l.2.inst = m) :
    ∃ l ∈ Γ.links, l.1.inst = n ∨ l.2.inst = n := by
  induction h with
  | refl => exact hm
  | tail _ hadj ih =>
    obtain ⟨l, hl, hj⟩ := hadj
    rcases hj with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact ih ⟨l, hl, Or.inl h₁⟩
    · exact ih ⟨l, hl, Or.inr h₂⟩

/-- **In a connected matching with a link, every instance has a position on `R`.** -/
theorem hasPosition_of_connected {Γ : TranscendentalSyntax.Interaction ι}
    (hΓ : IsMatching P R Γ) (hc : Connected Γ) {l₀ : Link} (hl₀ : l₀ ∈ Γ.links) :
    ∀ (n : Nat) i, Γ.instances[n]? = some i → HasPosition P R i := by
  intro n i hi
  have hn : n < Γ.instances.length := (List.getElem?_eq_some_iff.mp hi).1
  have hl₀' := ((hΓ.positionOn hl₀).1)
  obtain ⟨i₀, hi₀, -⟩ := hl₀'
  have h₀ : l₀.1.inst < Γ.instances.length := (List.getElem?_eq_some_iff.mp hi₀).1
  obtain ⟨l, hl, hln⟩ := touched_of_reaches ((hc.2 n hn).symm.trans (hc.2 _ h₀))
    ⟨l₀, hl₀, Or.inl rfl⟩
  rcases hln with rfl | rfl
  · obtain ⟨i', hi', hp⟩ := (hΓ.positionOn hl).1
    rw [hi] at hi'
    cases hi'
    exact ⟨_, hp⟩
  · obtain ⟨i', hi', hp⟩ := (hΓ.positionOn hl).2
    rw [hi] at hi'
    cases hi'
    exact ⟨_, hp⟩

theorem connected_movePositions {Γ : TranscendentalSyntax.Interaction ι} {π : ι → Nat → Nat}
    (hc : Connected Γ) : Connected (Γ.movePositions π) :=
  ⟨hc.1, fun n hn => (Interaction.reaches_movePositions_iff π Γ).2 (hc.2 n hn)⟩

/-- **A connected matching of `P` on `R` is solvable when the flow of every route is defined and
the flow of every closed route is defined and closes**: moved to the core's `programme`, it has an
order, and it is the path of a route or the matching of a closed route. -/
theorem OneSymbol.solvable_of_routes (hP : OneSymbol P R b E negAt posAt)
    (hpath : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
      ∃ a a', FlowOf (pathOfWord E j js) a a')
    (hcycle : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      IsClosedRoute E j js → FlowCloses (pathOfWord E j js))
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) (hc : Connected Γ) :
    Γ.Solvable P := by
  cases hlinks : Γ.links with
  | nil => exact ⟨Term.var, fun q hq => by simp [Interaction.equations, hlinks] at hq⟩
  | cons l₀ ls =>
    have hpos := hasPosition_of_connected hΓ hc (l₀ := l₀)
      (by rw [hlinks]; exact List.mem_cons_self)
    have ha : (Γ.movePositions (toTwo negAt)).Admissible (programme (flowsOn b E)) R :=
      admissible_iff.2 ⟨hP.isMatching_toTwo hP.mem hΓ, connected_movePositions hc⟩
    obtain ⟨d, x, hx⟩ := order_exists ha
    obtain ⟨j, js, hl, hj, hw⟩ := exists_word_of_order hx
    have hj' : HasPosition P R j := hpos _ _ (by simpa using hj)
    have hjs : ∀ j' ∈ js, HasPosition P R j' := by
      intro j' hj'
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hj'
      have hkd : k < d := hl ▸ (List.getElem?_eq_some_iff.mp hk).1
      exact hpos _ _ (by simpa [hk] using hw k hkd)
    show ∃ σ, Solves (Γ.equations P) σ
    rw [← hP.equations_toTwo hΓ]
    by_cases he : Edge (Γ.movePositions (toTwo negAt)) (x d) (x 0)
    · exact (solvable_iff_of_order_cycle hx ha he hl hj hw).2
        (hcycle j js hj' hjs (isClosedRoute_of_order hx ha he hl hj hw))
    · exact (solvable_iff_of_order_path hx ha he hl hj hw).2
        (hpath j js hj' hjs (isRoute_of_order hx ha hl hj hw))

theorem hasPosition_wordMatching {j : ι} {js : List ι} {closed : Bool}
    (hj : HasPosition P R j) (hjs : ∀ j' ∈ js, HasPosition P R j') :
    ∀ (n : Nat) i, (wordMatching j js closed).instances[n]? = some i → HasPosition P R i := by
  intro n i hi
  have hm : i ∈ j :: js := List.mem_of_getElem? hi
  rcases List.mem_cons.mp hm with rfl | h
  · exact hj
  · exact hjs i h

/-- **Proposition "Route flows"(3), first sentence** (RES-130, being placed in Paper IV
(Resources) Section 7.9, "Two positions per index"): a one-symbol programme on `R` satisfies (H)
on `R` exactly when the flow of every word that is a route is defined and the flow of every
closed route is defined and closes. No hypothesis on partners. -/
theorem OneSymbol.satisfiesH_iff_routes (hP : OneSymbol P R b E negAt posAt) :
    SatisfiesH P R ↔
      (∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
        ∃ a a', FlowOf (pathOfWord E j js) a a') ∧
      (∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsClosedRoute E j js →
        FlowCloses (pathOfWord E j js)) := by
  constructor
  · intro hH
    refine ⟨fun j js hj hjs hr => ?_, fun j js hj hjs hr => ?_⟩
    · have ha := admissible_wordMatching (A := R) (closed := false) hP.mem hr
        (fun h => absurd h Bool.false_ne_true)
      have hm := (admissible_iff.1 ha).1
      have hpos := hasPosition_wordMatching (closed := false) hj hjs
      have hs := hH _ (hP.isMatching_fromTwo hpos hm)
      rw [Interaction.Solvable, hP.equations_fromTwo hpos hm] at hs
      exact (path_solvable_iff hP.mem hr (A := R)).1 hs
    · have ha := admissible_wordMatching (A := R) (closed := true) hP.mem hr.1 fun _ => hr.2
      have hm := (admissible_iff.1 ha).1
      have hpos := hasPosition_wordMatching (closed := true) hj hjs
      have hs := hH _ (hP.isMatching_fromTwo hpos hm)
      rw [Interaction.Solvable, hP.equations_fromTwo hpos hm] at hs
      exact (cycle_solvable_iff hP.mem hr (A := R)).1 hs
  · rintro ⟨hpath, hcycle⟩
    exact satisfiesH_iff_connected.2 fun Γ hΓ hc => hP.solvable_of_routes hpath hcycle hΓ hc

theorem isClosedRoute_of_partners_on {E : ι → Term Symbol × Term Symbol} {S : ι → Prop}
    (h : ∀ i i', S i → S i' → Partners E i i') {j : ι} {js : List ι} (hj : S j)
    (hjs : ∀ j' ∈ js, S j') : IsClosedRoute E j js := by
  refine ⟨?_, h _ _ ?_ hj⟩
  · induction js generalizing j with
    | nil => trivial
    | cons j' js ih =>
      exact ⟨h j j' hj (hjs j' List.mem_cons_self),
        ih (hjs j' List.mem_cons_self) fun j'' h'' => hjs j'' (List.mem_cons_of_mem _ h'')⟩
  · rcases List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil j js)) with h' | h'
    · rw [h']
      exact hj
    · exact hjs _ h'

/-- **Proposition "Route flows"(3), second sentence** (RES-130, being placed in Paper IV
(Resources) Section 7.9, "Two positions per index"): let `P` be a one-symbol programme on `R` in
which every negative position is a partner of every positive one. Then `P` satisfies (H) on `R`
exactly when the flow of every word is defined and closes. -/
theorem OneSymbol.satisfiesH_iff_words (hP : OneSymbol P R b E negAt posAt)
    (hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i') :
    SatisfiesH P R ↔ ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      FlowCloses (pathOfWord E j js) := by
  rw [hP.satisfiesH_iff_routes]
  constructor
  · rintro ⟨-, hcycle⟩ j js hj hjs
    exact hcycle j js hj hjs (isClosedRoute_of_partners_on hpart hj hjs)
  · intro h
    refine ⟨fun j js hj hjs _ => ?_, fun j js hj hjs _ => h j js hj hjs⟩
    obtain ⟨z, hz⟩ := (flowCloses_iff _).mp (h j js hj hjs)
    exact exists_flowOf_of_realizes hz

/-- **The flow of every word is defined and closes exactly when (H) holds and every negative
position is a partner of every positive one**: the hypothesis on partners of Proposition "Route
flows"(3) follows from the closing of the words of two letters. -/
theorem OneSymbol.satisfiesH_and_partners_iff (hP : OneSymbol P R b E negAt posAt) :
    (SatisfiesH P R ∧ ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i') ↔
      ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
        FlowCloses (pathOfWord E j js) := by
  constructor
  · rintro ⟨hH, hpart⟩
    exact (hP.satisfiesH_iff_words hpart).1 hH
  · intro h
    have hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i' := by
      intro i i' hi hi'
      have hr := isClosedRoute_of_flowCloses E i [i'] (h i [i'] hi (by simpa using hi'))
      exact hr.1.1
    exact ⟨(hP.satisfiesH_iff_words hpart).2 h, hpart⟩

end OneSymbol

/-! ## The core's two-literal programmes -/

section TwoLiterals

variable {R : Symbol → Prop} {b : Symbol}

/-- Every index of the two-literal programme of the flows `E` has a position on any set of symbols
that holds `b`. -/
theorem hasPosition_flowsOn (hR : R b) (E : ι → Term Symbol × Term Symbol) (i : ι) :
    HasPosition (programme (flowsOn b E)) R i :=
  ⟨0, _, literalAt_flowsOn_zero b E i, hR⟩

/-- **The core's two-literal programme of the flows `E` is a one-symbol programme** on any set of
symbols that holds `b`, with its negative positions at `0` and its positive ones at `1`. -/
theorem oneSymbol_flowsOn (hR : R b) (E : ι → Term Symbol × Term Symbol) :
    OneSymbol (programme (flowsOn b E)) R b E (fun _ => 0) (fun _ => 1) where
  mem := hR
  neg i _ := literalAt_flowsOn_zero b E i
  pos i _ := literalAt_flowsOn_one b E i
  only i k h := by
    obtain ⟨a, ha, -⟩ := h
    rcases literalAt_flowsOn_eq_some ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Proposition "Route flows"(3) for the core's two-literal programmes** (RES-130, being placed
in Paper IV Section 7.9): when every negative position is a partner of every positive one, the
two-literal programme of the flows `E` satisfies (H) on `R` exactly when the flow of every word is
defined and closes. -/
theorem satisfiesH_flowsOn_iff_words (hR : R b) {E : ι → Term Symbol × Term Symbol}
    (hpart : ∀ i i', Partners E i i') :
    SatisfiesH (programme (flowsOn b E)) R ↔ ∀ j js, FlowCloses (pathOfWord E j js) := by
  rw [(oneSymbol_flowsOn hR E).satisfiesH_iff_words fun i i' _ _ => hpart i i']
  exact forall_congr' fun j => forall_congr' fun js =>
    ⟨fun h => h (hasPosition_flowsOn hR E j) fun j' _ => hasPosition_flowsOn hR E j',
      fun h _ _ => h⟩

/-- **The flow of every word of a two-literal programme is defined and closes exactly when (H)
holds and every negative position is a partner of every positive one.** -/
theorem satisfiesH_and_partners_flowsOn_iff (hR : R b) {E : ι → Term Symbol × Term Symbol} :
    (SatisfiesH (programme (flowsOn b E)) R ∧ ∀ i i', Partners E i i') ↔
      ∀ j js, FlowCloses (pathOfWord E j js) := by
  have h := (oneSymbol_flowsOn hR E).satisfiesH_and_partners_iff
  have hp := hasPosition_flowsOn hR E
  constructor
  · rintro ⟨hH, hpart⟩ j js
    exact h.1 ⟨hH, fun i i' _ _ => hpart i i'⟩ j js (hp j) fun j' _ => hp j'
  · intro hw
    obtain ⟨hH, hpart⟩ := h.2 fun j js _ _ => hw j js
    exact ⟨hH, fun i i' => hpart i i' (hp i) (hp i')⟩

end TwoLiterals

end Matchings
end Contraction
