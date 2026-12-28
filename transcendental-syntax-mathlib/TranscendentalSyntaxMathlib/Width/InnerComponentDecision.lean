import TranscendentalSyntaxMathlib.Width.InnerComponents
import TranscendentalSyntaxMathlib.Width.StepCycleDecision

/-!
# Deciding whether the inner components are bounded

The first sentence of Proposition 7.15(1) "Contraction" (RES-083) of Paper IV (Resources),
Section 7.8 ("Reductions"), by its proof (Appendix A.6, "Reductions"): whether the components of
the matchings of a finite programme `P` have bounded size, for an inner partner set `I`, is
decidable. By `boundedComponents_iff` (`Width/InnerComponents.lean`) they are bounded exactly when
`G_I` has no cycle, and this is decided on the cycles of the step graph that `cyclesOf`
(`Width/StepCycleDecision.lean`) lists: the "graph test on the positions" of the paragraph after
the proposition.

* **The cycles of `G_I` among those of the step graph** (`innerCycleB`, `innerCycleB_iff`,
  `hasInnerCycle_iff`). A step that returns to itself along edges of `G_I` lies on a cycle of
  `G_I` that visits no step twice (`exists_cycle_through`, `Width/StepCycles.lean`). Each edge of
  `G_I` is an edge of the step graph, so that cycle is a cycle of the step graph whose pairs all
  lie in `I`, and `cyclesOf` lists it (`mem_cyclesOf`). Conversely, the first step of a cycle of
  the step graph whose pairs all lie in `I` returns to itself along edges of `G_I`
  (`cycle_chain_and`, `transGen_of_cycle_chain`).
* **The decision** (`boundedComponentsB`, `boundedComponents_iff_boundedComponentsB`,
  `decideBoundedComponents`): the components are bounded exactly when no cycle of the step graph
  that visits no step twice, among those that `cyclesOf` lists, has all its pairs in `I`, computed
  from the clauses of `P`, a list `idx` of its indices, a decision of `R`, decidable equality on
  symbols and on indices, and a decision of `I`. This holds when `idx` lists every index, since
  `cyclesOf` then lists every such cycle (`mem_cyclesOf`).

Uses, from the core: `Clause`. From this package: `Width/InnerComponents.lean` (`PartnerSet`,
`InnerStepEdge`, `HasInnerCycle`, `BoundedComponents`, `boundedComponents_iff`),
`Width/StepCycleDecision.lean` (`cyclesOf`, `mem_cyclesOf`), `Width/StepCycles.lean`
(`exists_cycle_through`, `isStepCycle_coe_iff`) and `Width/WalkMatchings.lean` (`Step` with
`index`, `entry` and `exit`, `cycle_chain_iff`). From Mathlib: `Cycle` with `Cycle.Chain`,
`Cycle.Chain.imp` and `Cycle.chain_coe_cons`; `List.IsChain` with `List.isChain_pair` and
`List.isChain_cons_cons`; `List.relationReflTransGen_of_exists_isChain_cons`; `Relation.TransGen`
with `single`, `head'` and `head'_iff`; `Fintype` with `Fintype.ofList`. From Lean's library,
besides the rules of equality and of the connectives: `Bool`; `decide` with `decide_eq_true_iff`;
`Decidable` with `decidable_of_iff`, `DecidableEq`, `DecidablePred` and `DecidableRel`;
`List.any`, `List.cons_ne_nil` and `List.exists_cons_of_ne_nil`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Cycles as lists -/

section Lists

variable {α : Type*}

/-- **The first member of a list around which `r` holds returns to itself**: if the cycle of
`a :: t` is a chain of `r`, then `a` reaches `a` along `r`. -/
theorem transGen_of_cycle_chain {r : α → α → Prop} {a : α} {t : List α}
    (h : ((a :: t : List α) : Cycle α).Chain r) : Relation.TransGen r a a := by
  rw [Cycle.chain_coe_cons] at h
  cases t with
  | nil => exact .single (List.isChain_pair.mp h)
  | cons b t =>
    obtain ⟨hab, h'⟩ := List.isChain_cons_cons.mp h
    exact .head' hab (List.relationReflTransGen_of_exists_isChain_cons _ h' (by simp))

/-- **Two chains around one list** give a chain of the two relations together. -/
theorem cycle_chain_and {r r' : α → α → Prop} {W : List α} (hW : W ≠ [])
    (h : (W : Cycle α).Chain r) (h' : (W : Cycle α).Chain r') :
    (W : Cycle α).Chain fun a b => r a b ∧ r' a b :=
  (cycle_chain_iff hW).mpr fun i hi x y hx hy =>
    ⟨(cycle_chain_iff hW).mp h i hi x y hx hy, (cycle_chain_iff hW).mp h' i hi x y hx hy⟩

end Lists

/-! ## The decision -/

section Pairs

variable (I : ι × Nat → ι × Nat → Prop) [DecidableRel I]

/-- **Whether the pairs of a list of steps lie in `I`, around**: the pair of each step and the
next, the position at which the step is left and the one at which the next is entered, and the
pair of the last step and the first. It is `false` on the empty list (`innerCycleB_iff`). -/
def innerCycleB : List (Step ι) → Bool
  | [] => false
  | a :: t => decide (List.IsChain (fun s s' : Step ι => I (s.index, s.exit) (s'.index, s'.entry))
      (a :: (t ++ [a])))

variable {I}

/-- `innerCycleB` decides whether a list of steps is nonempty and has, around, all its pairs in
`I`. -/
theorem innerCycleB_iff {W : List (Step ι)} : innerCycleB I W = true ↔ W ≠ [] ∧
    (W : Cycle (Step ι)).Chain fun s s' => I (s.index, s.exit) (s'.index, s'.entry) := by
  cases W with
  | nil => simp [innerCycleB]
  | cons a t =>
    rw [innerCycleB, decide_eq_true_iff, Cycle.chain_coe_cons]
    exact ⟨fun h => ⟨List.cons_ne_nil a t, h⟩, fun h => h.2⟩

end Pairs

section Decision

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
  [DecidableEq ι] (I : ι × Nat → ι × Nat → Prop) [DecidableRel I] (idx : List ι)

/-- **Whether the components are bounded, computed** (Proposition 7.15(1), first sentence, with
its proof in Appendix A.6): no cycle of the step graph that `cyclesOf` lists has all its pairs in
`I`. This is correct when `idx` lists every index of `P`: then `cyclesOf` lists every cycle of
the step graph that visits no step twice (`mem_cyclesOf`), and a cycle of `G_I` is a cycle of the
whole step graph (`boundedComponents_iff_boundedComponentsB`). -/
def boundedComponentsB : Bool :=
  !(cyclesOf P R idx).any (innerCycleB I)

variable {P R I idx}

/-- **`G_I` has a cycle exactly when a listed cycle of the step graph has all its pairs in `I`**
(Appendix A.6, proof of Proposition 7.15). A step that returns to itself along edges of `G_I` lies
on a cycle of `G_I` that visits no step twice (`exists_cycle_through`); each edge of `G_I` is an
edge of the step graph, so that cycle is one of the step graph, and `cyclesOf` lists it
(`mem_cyclesOf`). Conversely, a cycle of the step graph whose pairs all lie in `I` is one of
`G_I`. -/
theorem hasInnerCycle_iff (hidx : ∀ j, j ∈ idx) :
    HasInnerCycle P R I ↔ ∃ W ∈ cyclesOf P R idx, innerCycleB I W = true := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, hst, hts⟩ := Relation.TransGen.head'_iff.mp hs
    obtain ⟨L, hnd, hch, -⟩ := exists_cycle_through hst hts
    exact ⟨s :: L, (mem_cyclesOf hidx).mpr (isStepCycle_coe_iff.mpr
      ⟨hnd, List.cons_ne_nil s L, hch.imp fun _ _ e => e.1⟩),
      innerCycleB_iff.mpr ⟨List.cons_ne_nil s L, hch.imp fun _ _ e => e.2⟩⟩
  · rintro ⟨W, hW, hb⟩
    obtain ⟨hne, hI⟩ := innerCycleB_iff.mp hb
    obtain ⟨-, hcw⟩ := isStepCycle_coe_iff.mp ((mem_cyclesOf hidx).mp hW)
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨a, transGen_of_cycle_chain (r := InnerStepEdge P R I) (cycle_chain_and hne hcw.2 hI)⟩

/-- **Proposition 7.15(1), first sentence: whether the components are bounded is computed** by
`boundedComponentsB`, from the clauses of `P`, a list `idx` of its indices and a decision of `I`
(RES-083; Paper IV (Resources), Section 7.8, with the proof in Appendix A.6). The indices are
finitely many, as `idx` lists them all (`Fintype.ofList`). -/
theorem boundedComponents_iff_boundedComponentsB (hI : PartnerSet P R I) (hidx : ∀ j, j ∈ idx) :
    BoundedComponents P R I ↔ boundedComponentsB P R I idx = true := by
  have : Fintype ι := Fintype.ofList idx hidx
  rw [boundedComponents_iff hI, hasInnerCycle_iff hidx]
  simp [boundedComponentsB]

/-- **Proposition 7.15(1), first sentence: whether the components of the matchings of `P` have
bounded size is decidable** (RES-083), by `boundedComponentsB`. -/
def decideBoundedComponents (hI : PartnerSet P R I) (hidx : ∀ j, j ∈ idx) :
    Decidable (BoundedComponents P R I) :=
  decidable_of_iff _ (boundedComponents_iff_boundedComponentsB hI hidx).symm

end Decision

end Matchings
end Contraction
