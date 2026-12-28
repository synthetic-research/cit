import TranscendentalSyntaxMathlib.Width.ContractionCounts

/-!
# The decision of the contraction

The third sentence of Proposition 7.15(1) "Contraction" (RES-083) of Paper IV (Resources), Section
7.8 ("Reductions"), with "decidable" and "computed": "If moreover the exposed arguments of the
decorations are linear, then (H) is decidable, and P satisfies it exactly when it satisfies H_d,
for a d computed from P". Here `d` is computed from the clauses of the indices in a list `idx`
that holds every index, and the check of `H_d` of Proposition 7.5(2) at this `d` decides (H).

* **A computed `d`** (`contractionHeightOf`, `contractionHeight_le_contractionHeightOf`): the
  bound on the heights on `R` of the shapes after their principal unifiers (`shapeHeightOf`) plus
  twice the bound on the size on `R` of the programme of the decorations (`decorationSizeOf`),
  both from `Width/ContractionCounts.lean`. Without a cycle of `G_I`, it is at least Lean's `d` of
  `Width/ContractionBound.lean` (`contractionHeight`).
* **The equivalence** (`satisfiesH_iff_satisfiesHeight_contractionHeightOf`): when the components
  of the matchings have bounded size ("If they do") and the decorations are linear at the
  decorated pairs ("If moreover"), `P` satisfies (H) on `R` exactly when it satisfies `H_d` for
  the computed `d`. (H) gives `H_d` for Lean's `d`
  (`satisfiesH_iff_satisfiesHeight_contractionHeight`), and so for every larger `d`
  (`SatisfiesHeight.mono`).
* **The decision** (`contraction_summaryCheck_iff`, `decideSatisfiesHOfBoundedComponents`): under
  the same hypotheses, the check of `H_d` (`summaryCheck`, Proposition 7.5(2),
  `Width/TreeSummaries.lean`) at the computed `d` passes exactly when `P` satisfies (H) on `R`.

Readings:
* "Decidable" is read as computable. The procedure is `summaryCheck P R c idx (contractionHeightOf
  P idx)`, a `Bool` that Lean evaluates from `P`, `R`, `c` and `idx`; the hypotheses are needed
  only for its correctness (`contraction_summaryCheck_iff`). Whether the components have bounded
  size is decided by `decideBoundedComponents` (`Width/InnerComponentDecision.lean`).
* The decision goes through the check of `H_d` of Proposition 7.5(2) at the computed `d`, not
  through the printed route ("row 4 for this partner set decides it"), which applies row 4 of
  Theorem 7.12 to the matchings of the decorations for the outer pairs.
* "The exposed arguments of the decorations are linear" is read, as in
  `Width/ContractionBound.lean`, at the places of the decorated pairs only (`hlin`). These places
  are the exposed occurrences of Section 7.8 (every outer partner is a place of a one-instance
  shape), so this is the paper's hypothesis, read on Lean's decorations; nothing is assumed at
  their other places. Whether it holds is not decided here: the decorations are indexed by the
  shapes, which `Width/ContractionCounts.lean` bounds in number but does not list.
* The computed `d` is far larger than the proof's `2|P^dec| + h′`, as the bounds behind it are
  crude. The decision holds in principle, as the sentence asks; on examples, the check at this `d`
  is out of reach.
* The symbol `c` plays the paper's `nil`.

Uses, from the core: `Clause`, the `arg` and `symbol` of a literal, `ResourceOverlay.Linear`. From
this package: `Width/ContractionCounts.lean` (`shapeHeightOf`, `decorationSizeOf`,
`maxHeightOnR_shape_le_shapeHeightOf`, `sizeOnR_decorations_le_decorationSizeOf`),
`Width/ContractionBound.lean` (`contractionHeight`,
`satisfiesH_iff_satisfiesHeight_contractionHeight`, `finite_shape`), `Width/InnerComponents.lean`
(`PartnerSet`, `BoundedComponents`, `HasInnerCycle`, `boundedComponents_iff`),
`Width/Decorations.lean` (`Shape`, `decorations`, `decoratedPairs`), `Width/TreeSummaries.lean`
(`summaryCheck`, `summaryCheck_iff`), `Width/RouteFlows.lean` (`literalAt`) and
`Width/Matchings.lean` (`SatisfiesH`, `SatisfiesHeight`, `SatisfiesHeight.mono`,
`SatisfiesHeight.satisfiesH`). From Mathlib: `Fintype`, `Fintype.ofFinite`, `Finset` and
`Finset.sup_le`. From Lean's library, besides its types with their constructors and fields and
the rules of equality and of the connectives: `Decidable`, `decidable_of_iff`, `Nat.add_le_add`
and `Nat.mul_le_mul_left`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}
  {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}

variable (P) in
/-- **A `d` computed from `P`** for the third sentence of Proposition 7.15(1) (RES-083): the bound
on the heights on `R` of the shapes after their principal unifiers (`shapeHeightOf`) plus twice
the bound on the size on `R` of the programme of the decorations (`decorationSizeOf`), both
computed from the clauses of the indices in `idx`. -/
def contractionHeightOf (idx : List ι) : Nat :=
  shapeHeightOf P idx + 2 * decorationSizeOf P idx

/-- **The computed `d` is at least Lean's `d`** (`contractionHeight`), without a cycle of `G_I`
and when `idx` holds every index: `shapeHeightOf` bounds the heights
(`maxHeightOnR_shape_le_shapeHeightOf`), and `decorationSizeOf` the size of the decorations
(`sizeOnR_decorations_le_decorationSizeOf`). -/
theorem contractionHeight_le_contractionHeightOf [DecidableEq Symbol] [Fintype ι]
    [Fintype (Shape P R I)] {idx : List ι} (hidx : ∀ j, j ∈ idx) (hI : PartnerSet P R I)
    (hc : ¬ HasInnerCycle P R I) : contractionHeight P R I ≤ contractionHeightOf P idx := by
  classical
  unfold contractionHeight contractionHeightOf
  exact Nat.add_le_add (Finset.sup_le fun k _ => maxHeightOnR_shape_le_shapeHeightOf hidx hI hc k)
    (Nat.mul_le_mul_left 2 (sizeOnR_decorations_le_decorationSizeOf hidx hI hc))

/-- **The third sentence of Proposition 7.15(1), with `d` computed** (RES-083; Appendix A.6):
when the components of the matchings of `P` have bounded size and the arguments on `R` of the
decorations at the places of the decorated pairs are linear, `P` satisfies (H) on `R` exactly
when it satisfies `H_d`, for `d` computed from the clauses of the indices in a list `idx` that
holds every index (`contractionHeightOf`). The symbol `c` plays the paper's `nil`. -/
theorem satisfiesH_iff_satisfiesHeight_contractionHeightOf [DecidableEq Symbol] [Fintype ι]
    (c : Symbol) {idx : List ι} (hidx : ∀ j, j ∈ idx) (hI : PartnerSet P R I)
    (hB : BoundedComponents P R I)
    (hlin : ∀ {q q' : Shape P R I × Nat}, decoratedPairs P R I q q' → ∀ a,
      literalAt (decorations P R I) q.1 q.2 = some a → R a.symbol →
        ResourceOverlay.Linear a.arg) :
    SatisfiesH P R ↔ SatisfiesHeight P R (contractionHeightOf P idx) := by
  have := finite_shape hB
  let _ : Fintype (Shape P R I) := Fintype.ofFinite _
  exact ⟨fun hH => ((satisfiesH_iff_satisfiesHeight_contractionHeight c hI hlin).mp hH).mono
      (contractionHeight_le_contractionHeightOf hidx hI ((boundedComponents_iff hI).mp hB)),
    SatisfiesHeight.satisfiesH⟩

/-- **(H) is the check of `H_d` at the computed `d`** (the third sentence of Proposition 7.15(1),
RES-083): when the components of the matchings of `P` have bounded size and the arguments on `R`
of the decorations at the places of the decorated pairs are linear, the check of Proposition
7.5(2) (`summaryCheck`) at `d = contractionHeightOf P idx` passes exactly when `P` satisfies (H)
on `R`, for a list `idx` that holds every index. The symbol `c` plays the paper's `nil`. -/
theorem contraction_summaryCheck_iff [DecidableEq Symbol] [DecidablePred R] [DecidableEq ι]
    [Fintype ι] (c : Symbol) {idx : List ι} (hidx : ∀ j, j ∈ idx) (hI : PartnerSet P R I)
    (hB : BoundedComponents P R I)
    (hlin : ∀ {q q' : Shape P R I × Nat}, decoratedPairs P R I q q' → ∀ a,
      literalAt (decorations P R I) q.1 q.2 = some a → R a.symbol →
        ResourceOverlay.Linear a.arg) :
    summaryCheck P R c idx (contractionHeightOf P idx) = true ↔ SatisfiesH P R :=
  (summaryCheck_iff P R c hidx _).trans
    (satisfiesH_iff_satisfiesHeight_contractionHeightOf c hidx hI hB hlin).symm

/-- **(H) is decidable** under the hypotheses of the third sentence of Proposition 7.15(1)
(RES-083), for a list `idx` that holds every index: by the check of `H_d` at the computed `d`
(`contraction_summaryCheck_iff`), through `decidable_of_iff`. -/
def decideSatisfiesHOfBoundedComponents [DecidableEq Symbol] [DecidablePred R] [DecidableEq ι]
    [Fintype ι] (c : Symbol) {idx : List ι} (hidx : ∀ j, j ∈ idx) (hI : PartnerSet P R I)
    (hB : BoundedComponents P R I)
    (hlin : ∀ {q q' : Shape P R I × Nat}, decoratedPairs P R I q q' → ∀ a,
      literalAt (decorations P R I) q.1 q.2 = some a → R a.symbol →
        ResourceOverlay.Linear a.arg) :
    Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (contraction_summaryCheck_iff c hidx hI hB hlin)

end Matchings
end Contraction
