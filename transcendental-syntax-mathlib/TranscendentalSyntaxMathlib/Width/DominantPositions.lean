import TranscendentalSyntaxMathlib.Width.TransferFolding

/-!
# Row 12: dominant positions

Row 12 ("dominant positions") of Table 5 of Theorem 7.12, "Decidable fragments" (RES-082), of
Paper IV (Resources), Section 7.7: each index with two or more positions on `R` has a dominant
one, and each other index at most one, such that the argument of a dominant position contains
every variable of the arguments on `R` of its index, and every pair of partners joins a dominant
position to one that is not dominant. Then (H) holds exactly when `H_d` does for the computed
`d = transferBoundOf P R idx`, and both whether `P` lies in the row and, when it does, whether it
satisfies (H) are decided from the clauses (the proof of row 12 in Appendix A.6, "Rows 9 and 12:
transfers").

* **The row** (`DominantChoice`, `DominantPositions`): a choice `dom` of at most one dominant
  position for each index, a full position (`FullPosition`), made for each index with two
  different positions on `R`, such that partners join a dominant position to one that is not.
* **A root** (`exists_root`): when each link of a connected interaction is read in one direction
  and no instance is entered twice, some instance reaches every instance along the links read in
  their direction: one whose set of instances reached is largest.
* **The links read in their direction** (`Enters`, `enters_inj`, `DominantChoice.enters_or_enters`):
  a link enters the instance of its dominant end; each link has exactly one dominant end, and an
  instance has at most one dominant occurrence, entered by at most one link.
* **Every instance is reached** (`DominantChoice.reached`): under (H), from the root, at its
  dominant occurrence or at its only occurrence on `R`, a route reaches every other instance at
  its dominant occurrence, entered: at each step it turns from the dominant occurrence of an
  instance to the end of the link that enters the next one, and crosses that link. The route
  never needs to leave a dominant occurrence along its link, as that link enters the instance of
  the dominant occurrence, from its other end, which is not dominant.
* **(H) and `H_d`** (`dominantPositions_satisfiesH_iff`): under (H), folding along the routes
  gives `H_d` for `d = transferBoundOf P R idx` (`satisfiesHeight_of_reached`); `H_d` gives (H).
* **The decisions**: `dominantPositionsB`, with `dominantPositionsB_iff`, decides whether `P` lies
  in the row by trying every choice of dominant positions (`dominantChoices`, read by
  `dominantOf`), each checked by `dominantChoiceB` (`dominantChoiceB_iff`), with partners found by
  `linkB`; `dominantPositions_summaryCheck_iff` decides (H) in the row, by the check of `H_d` of
  Proposition 7.5(2) at that `d`; `dominantPositionsDecision`, with
  `dominantPositionsDecision_eq_none_iff` and `dominantPositionsDecision_eq_some_iff`, and
  `dominantPositionsDecisionOn` on a list of every index, with
  `dominantPositionsDecisionOn_eq_none_iff` and `dominantPositionsDecisionOn_eq_some_iff`, return
  `none` outside row 12 and otherwise whether `P` satisfies (H).

The proof is the paper's, but for two points. First, the paper counts links and instances: when
some instance is entered by no link, the matching is a tree with one root, and otherwise it has
cycle rank 1; here a root is an instance whose set of instances reached is largest, which covers
both cases.
Second, folding, the identification of the instances of one class (not the paper's Folding of
Section 7.4), takes the place of the part *Compression*, as for row 9
(`Width/TransferFolding.lean`), so the bound `d = transferBoundOf P R idx` is not the paper's
`d_12(P)`. The decision of membership tries each of the choices of at most one dominant position
for each index, taken once; its cost is not formalised.

Uses, from the core: `Interaction` with `Linked`, `Reaches`, `argument`; `Interaction.Reaches.symm`,
`Interaction.Reaches.trans`, `Interaction.Reaches.exists_crossing`,
`Interaction.Linked.eq_of_linked`, `Literal.Complementary`, `Term.vars`. From Mathlib:
`Relation.ReflTransGen`, `Finset.exists_max_image`, `Finset.card_lt_card`,
`Finset.ssubset_iff_of_subset`, `List.sections`, `List.mem_sections`, `List.dedup`,
`List.forall₂_same`, `List.forall₂_map_left_iff`, `List.forall₂_map_right_iff`. From this package:
`Width/TransferFolding.lean` (`FullPosition`, `ReachedTransfer.exists_turn`, `transferBoundOf`,
`satisfiesHeight_of_reached`), `Width/TransferRuns.lean` (`ReachedTransfer`),
`Width/AddressAutomaton.lean` (`argument_of_literalAt`), `Width/TreeSummaries.lean` (`linkB`,
`linkB_iff`, `summaryCheck`, `summaryCheck_iff`), `Width/StepCycleDecision.lean` (`positionList`,
`mem_positionList`), `Width/WalkMatchings.lean` (`IsMatching.partners_of_linked`),
`Width/Matchings.lean` (`IsMatching`, `Connected`, `SatisfiesH`, `SatisfiesHeight`,
`SatisfiesHeight.satisfiesH`), `Width/RouteFlows.lean` (`literalAt`, `argAt`, `PositionOn`,
`IsMatching.positionOn`, `literal_eq_literalAt`, `exists_of_literal_eq_some`) and
`Width/ShiftGradedHypothesis.lean` (`IndexList`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification
open AddressAutomaton

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## The row -/

section Row

variable (P : ι → Clause Symbol) (R : Symbol → Prop)

/-- **A choice of dominant positions** (row 12 of Table 5 of Theorem 7.12, RES-082): at most one
dominant position `dom j` for each index `j`, and one for each index with two or more positions on
`R`, such that a dominant position is a full position, whose argument contains every variable of
the arguments on `R` of its index, and every pair of partners joins a dominant position to one
that is not dominant. Partners are the positions of complementary literals of a symbol in `R`, the
core's `Literal.Complementary`. -/
structure DominantChoice (dom : ι → Option Nat) : Prop where
  /-- A dominant position is a full position. -/
  full : ∀ {j : ι} {p : Nat}, dom j = some p → FullPosition P R j p
  /-- An index with two different positions on `R` has a dominant one. -/
  ne_none : ∀ {j : ι} {p q : Nat}, PositionOn P R j p → PositionOn P R j q → p ≠ q →
    dom j ≠ none
  /-- Every pair of partners joins a dominant position to one that is not dominant. -/
  partners : ∀ {j j' : ι} {p p' : Nat} {a a' : Literal Symbol}, literalAt P j p = some a →
    literalAt P j' p' = some a' → R a.symbol → a.Complementary a' →
      (dom j = some p ↔ dom j' ≠ some p')

/-- **Row 12 of Table 5, dominant positions** (Theorem 7.12, RES-082): the positions on `R` have a
choice of dominant positions. -/
def DominantPositions : Prop :=
  ∃ dom, DominantChoice P R dom

end Row

/-! ## A root -/

section Root

variable {Γ : TranscendentalSyntax.Interaction ι}

/-- **A root** (the proof of row 12): when each link of a connected interaction is read in one
direction, by a relation `E` between the instances at its two ends, and no instance is entered
twice, some instance reaches every instance along `E`. An instance whose set of instances reached
is largest reaches all: otherwise a link leaves that set, and is read into the instance at its
end inside the set, which is then the first instance, as no instance is entered twice; so the
other end of the link reaches more. -/
theorem exists_root {E : Nat → Nat → Prop} (hc : Connected Γ)
    (hlt : ∀ l ∈ Γ.links, l.1.inst < Γ.instances.length ∧ l.2.inst < Γ.instances.length)
    (hadj : ∀ l ∈ Γ.links, E l.1.inst l.2.inst ∨ E l.2.inst l.1.inst)
    (hin : ∀ {a a' b : Nat}, E a b → E a' b → a = a') :
    ∃ s < Γ.instances.length, ∀ m < Γ.instances.length, Relation.ReflTransGen E s m := by
  classical
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.range Γ.instances.length)
    (fun s => ((Finset.range Γ.instances.length).filter fun m =>
      Relation.ReflTransGen E s m).card)
    ⟨0, Finset.mem_range.mpr (List.length_pos_iff.mpr hc.1)⟩
  have hs' : s < Γ.instances.length := Finset.mem_range.mp hs
  refine ⟨s, hs', fun m hm => ?_⟩
  by_contra hsm
  -- A link from an instance `a` reached to an instance `b` that is not.
  have key : ∀ a b, Relation.ReflTransGen E s a → ¬ Relation.ReflTransGen E s b →
      b < Γ.instances.length → E a b ∨ E b a → False := by
    intro a b ha hb hblt hab
    rcases hab with hab | hba
    · exact hb (ha.tail hab)
    · have has : a = s := by
        rcases ha.cases_tail with h | ⟨c, hc', hca⟩
        · exact h
        · have e : c = b := hin hca hba
          rw [e] at hc'
          exact absurd hc' hb
      rw [has] at hba
      have hsub : (Finset.range Γ.instances.length).filter (fun m => Relation.ReflTransGen E s m) ⊆
          (Finset.range Γ.instances.length).filter (fun m => Relation.ReflTransGen E b m) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, Relation.ReflTransGen.head hba hx.2⟩
      have hbin : b ∈ (Finset.range Γ.instances.length).filter
          (fun m => Relation.ReflTransGen E b m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hblt, .refl⟩
      have hbout : b ∉ (Finset.range Γ.instances.length).filter
          (fun m => Relation.ReflTransGen E s m) :=
        fun h => hb (Finset.mem_filter.mp h).2
      have hlt' := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨b, hbin, hbout⟩)
      exact absurd (hmax b (Finset.mem_range.mpr hblt)) (not_le.mpr hlt')
  obtain ⟨l, hl, hcross⟩ := ((hc.2 s hs').symm.trans (hc.2 m hm)).exists_crossing
    (S := fun x => Relation.ReflTransGen E s x) Relation.ReflTransGen.refl hsm
  rcases hcross with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact key _ _ h₁ h₂ (hlt l hl).2 (hadj l hl)
  · exact key _ _ h₁ h₂ (hlt l hl).1 (hadj l hl).symm

end Root

/-! ## Every instance is reached -/

section Routes

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {dom : ι → Option Nat}
  {Γ : TranscendentalSyntax.Interaction ι}

/-- **A link enters** the instance `b` from the instance `a`, for the choice `dom`, when it joins
an occurrence of `a` to the dominant occurrence of `b`. -/
def Enters (dom : ι → Option Nat) (Γ : TranscendentalSyntax.Interaction ι) (a b : Nat) : Prop :=
  ∃ q p j, Γ.Linked ⟨a, q⟩ ⟨b, p⟩ ∧ Γ.instances[b]? = some j ∧ dom j = some p

/-- **No instance is entered twice**: the links that enter an instance meet its dominant
occurrence, which lies in at most one link. -/
theorem enters_inj (hΓ : IsMatching P R Γ) {a a' b : Nat} (h : Enters dom Γ a b)
    (h' : Enters dom Γ a' b) : a = a' := by
  obtain ⟨q, p, j, hl, hj, hp⟩ := h
  obtain ⟨q', p', j', hl', hj', hp'⟩ := h'
  obtain rfl : j = j' := Option.some.inj (hj.symm.trans hj')
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  exact congrArg Occurrence.inst (Interaction.Linked.eq_of_linked hΓ.disjoint hl.symm hl'.symm)

/-- **Each link enters one of its ends** (the proof of row 12): its two ends are partners, of
which exactly one is dominant. -/
theorem DominantChoice.enters_or_enters (hd : DominantChoice P R dom) (hΓ : IsMatching P R Γ)
    {l : Link} (hl : l ∈ Γ.links) :
    Enters dom Γ l.1.inst l.2.inst ∨ Enters dom Γ l.2.inst l.1.inst := by
  obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners l hl
  obtain ⟨j₁, hj₁, ha'⟩ := exists_of_literal_eq_some ha
  obtain ⟨j₂, hj₂, hb'⟩ := exists_of_literal_eq_some hb
  by_cases h₂ : dom j₂ = some l.2.pos
  · exact Or.inl ⟨l.1.pos, l.2.pos, j₂, Or.inl hl, hj₂, h₂⟩
  · exact Or.inr ⟨l.2.pos, l.1.pos, j₁, Or.inr hl, hj₁, (hd.partners ha' hb' hR hc).mpr h₂⟩

/-- **Row 12: every instance is reached** (the proof of row 12 in Appendix A.6): in row 12, under
(H), a connected matching with a link has an occurrence `o₀` on `R`, in a root of the links read
in their direction (`exists_root`), from which a route reaches every instance, entered at a full
position: its dominant occurrence, or `o₀`. Along a link that enters the next instance, the route
turns from the dominant occurrence of the instance it is in to the end of the link, or is already
there when that end is `o₀`; the end cannot be the dominant occurrence otherwise, as the link
joins it to a dominant one. -/
theorem DominantChoice.reached (hd : DominantChoice P R dom) (hH : SatisfiesH P R)
    (hΓ : IsMatching P R Γ) (hc : Connected Γ) (hl : Γ.links ≠ []) :
    ∃ o₀ j₀, Γ.instances[o₀.inst]? = some j₀ ∧ PositionOn P R j₀ o₀.pos ∧
      ∀ n j, Γ.instances[n]? = some j → (∀ p, ¬ PositionOn P R j p) ∨
        ∃ p d F, FullPosition P R j p ∧ ReachedTransfer P R Γ o₀ d ⟨n, p⟩ F := by
  have hlt : ∀ l ∈ Γ.links,
      l.1.inst < Γ.instances.length ∧ l.2.inst < Γ.instances.length := by
    intro l hl
    obtain ⟨⟨i, hi, -⟩, ⟨i', hi', -⟩⟩ := hΓ.positionOn hl
    exact ⟨(List.getElem?_eq_some_iff.mp hi).1, (List.getElem?_eq_some_iff.mp hi').1⟩
  obtain ⟨s, hs, hall⟩ := exists_root (E := Enters dom Γ) hc hlt
    (fun l hl => hd.enters_or_enters hΓ hl)
    (fun h h' => enters_inj hΓ h h')
  obtain ⟨js, hjs⟩ : ∃ js, Γ.instances[s]? = some js := ⟨_, List.getElem?_eq_getElem hs⟩
  -- The root has a position on `R`: it is entered, or a link enters another instance from it.
  have hpos : ∃ q, PositionOn P R js q := by
    obtain ⟨l, hl'⟩ := List.exists_mem_of_ne_nil _ hl
    have hx : ∀ x y, Enters dom Γ x y → x < Γ.instances.length → ∃ q, PositionOn P R js q := by
      intro x y hxy hx
      rcases ((hall x hx).tail hxy).cases_head with h | ⟨c, hsc, -⟩
      · obtain ⟨_, p, j, -, hj, hp⟩ := hxy
        rw [← h] at hj
        obtain rfl : j = js := Option.some.inj (hj.symm.trans hjs)
        exact ⟨p, (hd.full hp).1⟩
      · obtain ⟨q, _, _, hlink, -, -⟩ := hsc
        obtain ⟨a, _, ha, -, hR, -⟩ := hΓ.partners_of_linked hlink
        obtain ⟨j', hj', hja⟩ := exists_of_literal_eq_some ha
        obtain rfl : j' = js := Option.some.inj (hj'.symm.trans hjs)
        exact ⟨q, a, hja, hR⟩
    rcases hd.enters_or_enters hΓ hl' with h | h
    · exact hx _ _ h (hlt l hl').1
    · exact hx _ _ h (hlt l hl').2
  -- The start: the dominant position of the root, or its only position on `R`.
  obtain ⟨p₀, hfull₀⟩ : ∃ p₀, FullPosition P R js p₀ := by
    cases hds : dom js with
    | some p => exact ⟨p, hd.full hds⟩
    | none =>
      obtain ⟨q, hq⟩ := hpos
      refine ⟨q, hq, fun q' hq' y hy => ?_⟩
      by_cases hqq : q' = q
      · rw [← hqq]
        exact hy
      · exact absurd hds (hd.ne_none hq' hq hqq)
  have h₀ : ∃ j, Γ.instances[(⟨s, p₀⟩ : Occurrence).inst]? = some j ∧
      PositionOn P R j (⟨s, p₀⟩ : Occurrence).pos := ⟨js, hjs, hfull₀.1⟩
  obtain ⟨θ, hθ⟩ := hH Γ hΓ
  obtain ⟨a₀, ha₀, -⟩ := id hfull₀.1
  have hv₀ : (Γ.argument P ⟨s, p₀⟩).map (·.subst θ) =
      some ((a₀.arg.rename (slot s)).subst θ) := by
    rw [argument_of_literalAt (o := ⟨s, p₀⟩) hjs ha₀]
    rfl
  -- Along the links read in their direction, each instance is entered at a full position.
  have hQ : ∀ m, Relation.ReflTransGen (Enters dom Γ) s m → ∀ j, Γ.instances[m]? = some j →
      ∃ p F, FullPosition P R j p ∧ ReachedTransfer P R Γ ⟨s, p₀⟩ .down ⟨m, p⟩ F ∧
        (dom j = some p ∨ (⟨m, p⟩ : Occurrence) = ⟨s, p₀⟩) := by
    intro m hm
    induction hm with
    | refl =>
      intro j hj
      obtain rfl : j = js := Option.some.inj (hj.symm.trans hjs)
      exact ⟨p₀, _, hfull₀, .start .down, Or.inr rfl⟩
    | @tail b c _ hbc ih =>
      intro j' hj'
      obtain ⟨q, p, j'', hlink, hj'', hdp⟩ := hbc
      obtain rfl : j'' = j' := Option.some.inj (hj''.symm.trans hj')
      obtain ⟨a, a', ha, ha', hR, hcomp⟩ := hΓ.partners_of_linked hlink
      obtain ⟨j, hj, hja⟩ := exists_of_literal_eq_some ha
      have hja' : literalAt P j'' p = some a' :=
        (literal_eq_literalAt (o := ⟨c, p⟩) hj'').symm.trans ha'
      obtain ⟨p₁, F, hfull, hreach, hdom⟩ := ih j hj
      have hq : PositionOn P R j q := ⟨a, hja, hR⟩
      have hup : ∃ G, ReachedTransfer P R Γ ⟨s, p₀⟩ .up ⟨b, q⟩ G := by
        by_cases hqp : q = p₁
        · rw [hqp]
          rcases hdom with hdom | hdom
          · exact absurd hdp ((hd.partners hja hja' hR hcomp).mp (by rw [hqp]; exact hdom))
          · rw [hdom]
            exact ⟨_, .start .up⟩
        · exact hreach.exists_turn hΓ h₀ hθ hv₀ hj hq hqp (hfull.2 q hq)
      obtain ⟨G, hG⟩ := hup
      exact ⟨p, G, hd.full hdp, .link hG hlink, Or.inl hdp⟩
  refine ⟨⟨s, p₀⟩, js, hjs, hfull₀.1, fun n j hj => Or.inr ?_⟩
  obtain ⟨p, F, hfull, hreach, -⟩ := hQ n (hall n (List.getElem?_eq_some_iff.mp hj).1) j hj
  exact ⟨p, .down, F, hfull, hreach⟩

end Routes

/-! ## (H) and `H_d` -/

section Bound

variable [DecidableEq ι] [DecidableEq Symbol] {P : ι → Clause Symbol} {R : Symbol → Prop}
  [DecidablePred R] {idx : List ι}

/-- **Row 12 of Theorem 7.12 in a computed bound** (RES-082; the proof of row 12 in Appendix
A.6): a finite programme in row 12, with its indices listed in `idx`, satisfies (H) on `R` exactly
when it satisfies `H_d` for `d = transferBoundOf P R idx`, the largest height of an argument on
`R` plus the number of pairs of the folded equations. This `d` is computed from the clauses; it is
not the paper's `d_12(P)`. The symbol `z` plays the paper's `nil`. -/
theorem dominantPositions_satisfiesH_iff (hidx : ∀ j, j ∈ idx) (z : Symbol)
    (h : DominantPositions P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (transferBoundOf P R idx) := by
  obtain ⟨dom, hd⟩ := h
  exact ⟨fun hH => satisfiesHeight_of_reached hH hidx z fun Γ hΓ hc hl => hd.reached hH hΓ hc hl,
    SatisfiesHeight.satisfiesH⟩

end Bound

/-! ## The choices of dominant positions -/

section Clauses

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (idx : List ι)

/-- The dominant position that a list of choices gives an index: that of its first entry for the
index, and none when it has none. -/
def dominantOf (L : List (ι × Option Nat)) (j : ι) : Option Nat :=
  (L.find? fun e => e.1 = j).bind Prod.snd

/-- **The choices of dominant positions**: for each index in `idx`, taken once, no dominant
position or one of its positions on `R`. -/
def dominantChoices : List (List (ι × Option Nat)) :=
  (idx.dedup.map fun j => (none :: (positionList P R j).map some).map fun o => (j, o)).sections

/-- **Whether `dom` is a choice of dominant positions**, read from the clauses of the indices in
`idx`: at each index, its dominant position, if any, is a position on `R` whose argument holds
every variable of the arguments on `R`; it has one when it has two different positions on `R`; and
any two partners, found by `linkB`, join a dominant position to one that is not dominant. -/
def dominantChoiceB (dom : ι → Option Nat) : Bool :=
  decide (∀ j ∈ idx,
    (∀ p ∈ (dom j).toList, p ∈ positionList P R j ∧ ∀ q ∈ positionList P R j,
      ∀ y ∈ (argAt P j q).vars, y ∈ (argAt P j p).vars) ∧
    (dom j ≠ none ∨ ∀ p ∈ positionList P R j, ∀ q ∈ positionList P R j, p = q) ∧
    ∀ p ∈ positionList P R j, ∀ j' ∈ idx, ∀ p' ∈ positionList P R j',
      linkB P R j p j' p' = true → (dom j = some p ↔ dom j' ≠ some p'))

/-- **Whether `P` lies in row 12**, read from the clauses of the indices in `idx`: one of the
choices of dominant positions passes `dominantChoiceB`. -/
def dominantPositionsB : Bool :=
  (dominantChoices P R idx).any fun L => dominantChoiceB P R idx (dominantOf L)

variable {P R idx}

/-- The list that gives each index of `Q` its choice under `f` gives each of them that choice. -/
theorem dominantOf_map {f : ι → Option Nat} {Q : List ι} {j : ι} (hj : j ∈ Q) :
    dominantOf (Q.map fun j => (j, f j)) j = f j := by
  unfold dominantOf
  induction Q with
  | nil => exact absurd hj List.not_mem_nil
  | cons j₀ Q ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases h : j₀ = j
    · subst h
      simp
    · have hj' : j ∈ Q := (List.mem_cons.mp hj).resolve_left (Ne.symm h)
      have hne : (decide (j₀ = j)) = false := by simpa using h
      rw [hne]
      exact ih hj'

omit [DecidableEq Symbol] in
/-- **The choices of dominant positions are listed**: a choice of a position on `R`, or none, for
each index is one of `dominantChoices`, on the indices of `idx`. -/
theorem map_mem_dominantChoices {f : ι → Option Nat}
    (hf : ∀ j p, f j = some p → PositionOn P R j p) :
    (idx.dedup.map fun j => (j, f j)) ∈ dominantChoices P R idx := by
  rw [dominantChoices, List.mem_sections, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun j _ => ?_
  cases h : f j with
  | none => exact List.mem_map.mpr ⟨none, List.mem_cons_self, rfl⟩
  | some p =>
    exact List.mem_map.mpr ⟨some p, List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨p, mem_positionList.mpr (hf j p h), rfl⟩), rfl⟩

omit [DecidableEq ι] in
/-- **The check of a choice is correct**: when `idx` lists every index, `dominantChoiceB` passes
exactly when `dom` is a choice of dominant positions. -/
theorem dominantChoiceB_iff (hidx : ∀ j, j ∈ idx) {dom : ι → Option Nat} :
    dominantChoiceB P R idx dom = true ↔ DominantChoice P R dom := by
  rw [dominantChoiceB, decide_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun {j p} hp => ?_, fun {j p q} hp hq hpq => ?_,
      fun {j j' p p' a a'} ha ha' hR hc => ?_⟩
    · obtain ⟨h₁, -, -⟩ := h j (hidx j)
      obtain ⟨hmem, hvars⟩ := h₁ p (Option.mem_toList.mpr hp)
      exact ⟨mem_positionList.mp hmem, fun q hq y hy => hvars q (mem_positionList.mpr hq) y hy⟩
    · obtain ⟨-, h₂, -⟩ := h j (hidx j)
      rcases h₂ with h₂ | h₂
      · exact h₂
      · exact absurd (h₂ p (mem_positionList.mpr hp) q (mem_positionList.mpr hq)) hpq
    · obtain ⟨-, -, h₃⟩ := h j (hidx j)
      exact h₃ p (mem_positionList.mpr ⟨a, ha, hR⟩) j' (hidx j') p'
        (mem_positionList.mpr ⟨a', ha', hc.2.1 ▸ hR⟩) (linkB_iff.mpr ⟨a, a', ha, ha', hR, hc⟩)
  · intro hd j _
    refine ⟨fun p hp => ?_, ?_, fun p _ j' _ p' _ hl => ?_⟩
    · have hf := hd.full (Option.mem_toList.mp hp)
      exact ⟨mem_positionList.mpr hf.1, fun q hq y hy => hf.2 q (mem_positionList.mp hq) y hy⟩
    · by_cases h : dom j = none
      · refine Or.inr fun p hp q hq => ?_
        by_contra hpq
        exact hd.ne_none (mem_positionList.mp hp) (mem_positionList.mp hq) hpq h
      · exact Or.inl h
    · obtain ⟨a, a', ha, ha', hR, hc⟩ := linkB_iff.mp hl
      exact hd.partners ha ha' hR hc

/-- **The check of row 12 is correct**: when `idx` lists every index, `dominantPositionsB` passes
exactly when `P` lies in row 12. A choice of dominant positions matters only at the indices, where
it is one of the listed choices (`map_mem_dominantChoices`, `dominantOf_map`), so the search is
complete. -/
theorem dominantPositionsB_iff (hidx : ∀ j, j ∈ idx) :
    dominantPositionsB P R idx = true ↔ DominantPositions P R := by
  rw [dominantPositionsB, List.any_eq_true]
  constructor
  · rintro ⟨L, -, hL⟩
    exact ⟨dominantOf L, (dominantChoiceB_iff hidx).mp hL⟩
  · rintro ⟨dom, hd⟩
    refine ⟨_, map_mem_dominantChoices fun j p h => (hd.full h).1, ?_⟩
    have e : dominantOf (idx.dedup.map fun j => (j, dom j)) = dom :=
      funext fun j => dominantOf_map (List.mem_dedup.mpr (hidx j))
    rw [e]
    exact (dominantChoiceB_iff hidx).mpr hd

/-- **Whether `P` lies in row 12 is decidable**, for a programme with finitely many indices,
listed in `idx`: by `dominantPositionsB`, through `decidable_of_iff`. -/
def decideDominantPositions (hidx : ∀ j, j ∈ idx) : Decidable (DominantPositions P R) :=
  decidable_of_iff _ (dominantPositionsB_iff hidx)

end Clauses

/-! ## The decisions -/

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

variable {P R} in
/-- **(H) in row 12 is a check of `H_d`** (Theorem 7.12, RES-082): for a programme of row 12 with
its indices listed in `idx`, the check of Proposition 7.5(2) at `d = transferBoundOf P R idx`
passes exactly when `P` satisfies (H) on `R`. The symbol `z` plays the paper's `nil`. -/
theorem dominantPositions_summaryCheck_iff {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (h : DominantPositions P R) :
    summaryCheck P R z idx (transferBoundOf P R idx) = true ↔ SatisfiesH P R :=
  (summaryCheck_iff P R z hidx _).trans (dominantPositions_satisfiesH_iff hidx z h).symm

variable {P R} in
/-- **(H) is decidable in row 12**, for a programme with finitely many indices, listed in `idx`:
by the check of `H_d` for `d = transferBoundOf P R idx`. -/
def decideSatisfiesHOfDominantPositions {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (h : DominantPositions P R) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (dominantPositions_summaryCheck_iff z hidx h)

/-- **The decision of (H) in row 12**: `none` when `P` does not lie in row 12, and otherwise the
check of `H_d` for the computed `d = transferBoundOf P R idx`. The symbol `z` plays the paper's
`nil`. The answers mean this only when `idx` lists every index; `dominantPositionsDecisionOn`
takes the list with the proof that it lists every index. -/
def dominantPositionsDecision (idx : List ι) : Option Bool :=
  if dominantPositionsB P R idx then some (summaryCheck P R z idx (transferBoundOf P R idx))
  else none

variable {P R}

/-- **`dominantPositionsDecision` says when it does not apply**: it returns `none` exactly when
`P` does not lie in row 12. -/
theorem dominantPositionsDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    dominantPositionsDecision P R z idx = none ↔ ¬ DominantPositions P R := by
  unfold dominantPositionsDecision
  split
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun h' => absurd ((dominantPositionsB_iff hidx).mp h) h'⟩
  · rename_i h
    exact ⟨fun _ hr => h ((dominantPositionsB_iff hidx).mpr hr), fun _ => rfl⟩

/-- **`dominantPositionsDecision` decides (H) in row 12**: when `idx` lists every index, it
returns `some v` exactly when `P` lies in row 12 and `v` says whether `P` satisfies (H) on `R`. -/
theorem dominantPositionsDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    dominantPositionsDecision P R z idx = some v ↔
      DominantPositions P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold dominantPositionsDecision
  split
  · rename_i h
    have hr := (dominantPositionsB_iff hidx).mp h
    rw [Option.some.injEq, ← dominantPositions_summaryCheck_iff z hidx hr]
    exact ⟨fun hv => ⟨hr, by rw [hv]⟩, fun ⟨_, hv⟩ => Bool.eq_iff_iff.mpr hv.symm⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'),
      fun ⟨hr, _⟩ => absurd ((dominantPositionsB_iff hidx).mpr hr) h⟩

variable (P R)

/-- **The decision of (H) in row 12 on a list of every index**: `dominantPositionsDecision` on the
list of `idx`, whose answers need no further hypothesis (`dominantPositionsDecisionOn_eq_none_iff`,
`dominantPositionsDecisionOn_eq_some_iff`). -/
def dominantPositionsDecisionOn (idx : IndexList ι) : Option Bool :=
  dominantPositionsDecision P R z idx.list

variable {P R}

/-- **`dominantPositionsDecisionOn` says when it does not apply**: it returns `none` exactly when
`P` does not lie in row 12. -/
theorem dominantPositionsDecisionOn_eq_none_iff (idx : IndexList ι) :
    dominantPositionsDecisionOn P R z idx = none ↔ ¬ DominantPositions P R :=
  dominantPositionsDecision_eq_none_iff z idx.mem_list

/-- **`dominantPositionsDecisionOn` decides (H) in row 12** (Theorem 7.12, RES-082, row 12 of its
Table 5): it returns `some v` exactly when `P` lies in row 12 and `v` says whether `P` satisfies
(H) on `R`. -/
theorem dominantPositionsDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    dominantPositionsDecisionOn P R z idx = some v ↔
      DominantPositions P R ∧ (v = true ↔ SatisfiesH P R) :=
  dominantPositionsDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
