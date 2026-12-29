import TranscendentalSyntaxMathlib.Width.RouteHeights

/-!
# Uniform height from the flows of the words

Proposition "Route flows"(1) (RES-130) of Paper IV (Resources), Section 7.9 ("Two positions per
index"), read on the words of a one-symbol programme, as in the proof of Theorem 7.20(3) "Two
clauses suffice" (RES-131, Appendix A.6).

* **`UH` from the flows of the words** (`OneSymbol.uniformHeight_iff_words`): a one-symbol
  programme with finitely many indices that satisfies (H) on `R` has uniform height on `R`
  exactly when the flows of its words over its indices with positions are finitely many, up to
  renaming.
* **Routes.** In Theorem 7.20, where every negative position is a partner of every positive one,
  the paper reads `UH` off the flows of the words: there, under (H), the closed routes are the
  words and the words read backwards. Here no partner condition is assumed: `UH` is read off the
  flows of the routes (`OneSymbol.route_flows_cover_of_height`, `OneSymbol.uniformHeight_iff`),
  and a word whose flow is defined is a route (`isRoute_of_realizes`, `realizes_of_flowOf`).

The theorem has a module of its own, beside `Width/RouteHeights.lean`, so that the modules that
read `UH` off the flows of the words, such as `Width/OneOrbit.lean`, need not import the counts
of `Width/TwoClauseCounts.lean`.

Uses, from the core: `Clause`; `Term` with `pair`; `GroundBasis.Variant`. From this package:
`Width/RouteFlows.lean` (`OneSymbol`, `HasPosition`), `Width/RouteHeights.lean`
(`OneSymbol.route_flows_cover_of_height`, `OneSymbol.uniformHeight_iff`), `Width/Matchings.lean`
(`SatisfiesH`, `UniformHeight`), `Width/ProgrammeWords.lean` (`pathOfWord`,
`isRoute_of_realizes`) and `Width/SharedValues.lean` (`FlowOf`, `realizes_of_flowOf`). From
Mathlib: `Fintype`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction GroundBasis GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- **`UH` from the flows of the words**, from Proposition 7.19 "Route flows" (1) (RES-130), as in
the proof of Theorem 7.20(3), Appendix A.6: a one-symbol programme with finitely many indices
that satisfies (H) on `R` has uniform height on `R` exactly when the flows of its words over its
indices with positions are finitely many, up to renaming. -/
theorem OneSymbol.uniformHeight_iff_words [Fintype ι] {P : ι → Clause Symbol} {R : Symbol → Prop}
    {b : Symbol} {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt) (hH : SatisfiesH P R) :
    UniformHeight P R ↔ ∃ M : List (Term Symbol), ∀ j js, HasPosition P R j →
      (∀ j' ∈ js, HasPosition P R j') → ∀ a a', FlowOf (pathOfWord E j js) a a' →
        ∃ G ∈ M, Variant (.pair a a') G := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨M, hM⟩ := hP.route_flows_cover_of_height hd
    exact ⟨M, fun j js hj hjs a a' hf => hM j js hj hjs
      (isRoute_of_realizes E j js a a' (realizes_of_flowOf hf)) a a' hf⟩
  · rintro ⟨M, hM⟩
    exact (hP.uniformHeight_iff hH).mpr ⟨M, fun j js hj hjs _ a a' hf => hM j js hj hjs a a' hf⟩

end Matchings
end Contraction
