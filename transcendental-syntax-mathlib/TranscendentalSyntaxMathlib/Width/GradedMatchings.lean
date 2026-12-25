import TranscendentalSyntaxMathlib.Width.GradedRounds
import TranscendentalSyntaxMathlib.Width.GradedUnifiers

/-!
# Graded clauses: row 14's bound on matchings

Row 14 ("graded") of Table 5 of Theorem 7.12 (RES-082) of Paper IV (Resources) at main 1bc4e5e9,
being placed in Paper IV Section 7 with Proposition "Graded clauses", gives the bound `d := h :=
hgt(P)`: a graded programme satisfies (H) on `R` exactly when it satisfies `H_h` (Definition 7.2,
RES-072). `H_h` implies (H) by definition (`SatisfiesHeight.satisfiesH`). For the converse, this
module reads the equations of a matching as a system of equations that one depth map serves:
* the arguments on `R` of the occurrences of a matching (`argumentsOn`), renamed apart by their
  instances, are terms of height at most `h` that one depth map serves (`exists_depthMap`);
* the equations of its links (the core's `Interaction.equations`) join two of these terms
  (`IsMatching.equations_mem`);

and applies `graded_ground_unifier` of `Width/GradedUnifiers.lean`, which cuts any unifier at the
height `h`. So a solvable matching of a graded programme has a ground unifier under which every
argument on `R` of every instance, linked or not, has height at most `h`
(`graded_ground_unifier_of_solvable`): (H) implies `H_h` (`graded_satisfiesHeight`), and the two
are equivalent (`graded_satisfiesH_iff`, `graded_satisfiesH_iff_hgt`); in particular (H) implies
`UH` on graded programmes (`graded_uniformHeight`).

The proof uses neither the cells of a matching nor Lemma 7.1 (RES-071), which the placed proof of
row 14 cites; nor any principal unifier. Of the matching it uses only that each link joins two
literals on `R`: not that their arguments unify alone, nor that the links are disjoint. The
decision of `H_h`, through Proposition 7.5(2) (RES-075), is `summaryCheck_iff` and
`decideSatisfiesHeight` of `Width/TreeSummaries.lean`; `Width/GradedDecision.lean` uses it for the
decisions of row 14, and `Width/VariablesOrGround.lean`, through them, for those of row 1.

Uses, from the core: `Interaction.equations`, `Interaction.argument`, `Interaction.Solvable`,
`Interaction.occurrences`, `Interaction.mem_occurrences_iff`, `Interaction.literal_eq_some`,
`slot`, `Term.rename`; `FiniteUnification.Solves`; `ProtectedFork.height`; `Term.Absent`. From
this package: `Width/GradedUnifiers.lean` (`graded_ground_unifier`), `Width/Matchings.lean`
(`IsMatching`, `GradedProgramme`, `HeightsAtMost`, `hgt`, `SatisfiesH`, `SatisfiesHeight`,
`UniformHeight`), `Width/Rounds.lean` (`height_rename`) and `Width/GradedRounds.lean`
(`exists_depthMap`, `exists_mem_of_literal`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ProtectedFork FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}

section Arguments

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (Γ : TranscendentalSyntax.Interaction ι)

open scoped Classical in
/-- The argument on `R` at an occurrence, renamed by its instance: `t_r^γ`. -/
noncomputable def argumentOn (o : Occurrence) : Option (Term Symbol) :=
  (Γ.literal P o).bind fun a => if R a.symbol then some (a.arg.rename (slot o.inst)) else none

/-- The arguments on `R` of the occurrences of `Γ`, linked or not, renamed by their instances. -/
noncomputable def argumentsOn : List (Term Symbol) :=
  (Γ.occurrences P).filterMap (argumentOn P R Γ)

variable {P R Γ}

theorem argumentOn_eq_some {o : Occurrence} {t : Term Symbol} :
    argumentOn P R Γ o = some t ↔
      ∃ a, Γ.literal P o = some a ∧ R a.symbol ∧ a.arg.rename (slot o.inst) = t := by
  unfold argumentOn
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    by_cases hR : R a.symbol
    · rw [ite_eq_left hR] at h
      exact ⟨a, ha, hR, Option.some.inj h⟩
    · rw [ite_eq_right hR] at h
      cases h
  · rintro ⟨a, ha, hR, rfl⟩
    exact ⟨a, ha, by rw [ite_eq_left hR]⟩

theorem mem_argumentsOn {t : Term Symbol} :
    t ∈ argumentsOn P R Γ ↔
      ∃ o a, Γ.literal P o = some a ∧ R a.symbol ∧ a.arg.rename (slot o.inst) = t := by
  unfold argumentsOn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, -, h⟩
    exact ⟨o, argumentOn_eq_some.mp h⟩
  · rintro ⟨o, a, ha, hR, rfl⟩
    exact ⟨o, Interaction.mem_occurrences_iff.mpr ⟨_, Interaction.literal_eq_some.mp ha⟩,
      argumentOn_eq_some.mpr ⟨a, ha, hR, rfl⟩⟩

/-- Each equation of an interaction is that of one of its links. -/
theorem mem_equations {e : Equation Symbol} (he : e ∈ Γ.equations P) :
    ∃ l ∈ Γ.links, Γ.argument P l.1 = some e.1 ∧ Γ.argument P l.2 = some e.2 := by
  obtain ⟨l, hl, hf⟩ := List.mem_filterMap.mp he
  refine ⟨l, hl, ?_⟩
  revert hf
  cases h1 : Γ.argument P l.1 <;> cases h2 : Γ.argument P l.2 <;> simp
  rintro rfl
  exact ⟨rfl, rfl⟩

/-- **The equations of a matching join arguments on `R`.** -/
theorem IsMatching.equations_mem (hΓ : IsMatching P R Γ) :
    ∀ e ∈ Γ.equations P, e.1 ∈ argumentsOn P R Γ ∧ e.2 ∈ argumentsOn P R Γ := by
  intro e he
  obtain ⟨l, hl, h1, h2⟩ := mem_equations he
  obtain ⟨a, b, ha, hb, hR, -, hab, -⟩ := hΓ.partners l hl
  simp only [Interaction.argument, ha, hb, Option.map_some, Option.some.injEq] at h1 h2
  exact ⟨mem_argumentsOn.mpr ⟨l.1, a, ha, hR, h1⟩,
    mem_argumentsOn.mpr ⟨l.2, b, hb, hab ▸ hR, h2⟩⟩

end Arguments

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **A solvable matching of a graded programme has a short ground unifier** (row 14 of Table 5
of Theorem 7.12, RES-082, of Paper IV (Resources) at main 1bc4e5e9, being placed in Paper IV
Section 7 with Proposition "Graded clauses"): if the arguments on `R` have height at most `H`,
then a solvable matching has a ground unifier under which every argument on `R` of every
instance, linked or not, has height at most `H`. -/
theorem graded_ground_unifier_of_solvable (c : Symbol) (hP : GradedProgramme P R) {H : Nat}
    (hH : HeightsAtMost P R H) {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ)
    (hs : Γ.Solvable P) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ H := by
  obtain ⟨δ, hδ⟩ := exists_depthMap hP Γ
  obtain ⟨ρ, hρ⟩ := hs
  have hts : ∀ t ∈ argumentsOn P R Γ, depthOK δ 0 t ∧ height t ≤ H := by
    intro t ht
    obtain ⟨o, a, ha, hR, rfl⟩ := mem_argumentsOn.mp ht
    obtain ⟨i, -, hmem⟩ := exists_mem_of_literal ha
    exact ⟨hδ o a ha hR, by rw [height_rename]; exact hH i a hmem hR⟩
  obtain ⟨σ, hσ, hg, hh⟩ := GradedFlows.graded_ground_unifier c H δ (argumentsOn P R Γ) hts
    (Γ.equations P) hΓ.equations_mem hρ
  exact ⟨σ, hσ, hg, fun o a ha hR => hh _ (mem_argumentsOn.mpr ⟨o, a, ha, hR, rfl⟩)⟩

/-- **(H) implies `H_H` on graded programmes** of height at most `H` (row 14 of Table 5 of
Theorem 7.12, RES-082, with Definition 7.2, RES-072, of Paper IV at main 1bc4e5e9, being placed
in Paper IV Section 7). -/
theorem graded_satisfiesHeight (c : Symbol) (hP : GradedProgramme P R) {H : Nat}
    (hH : HeightsAtMost P R H) (h : SatisfiesH P R) : SatisfiesHeight P R H :=
  fun _ hΓ => graded_ground_unifier_of_solvable c hP hH hΓ (h _ hΓ)

/-- **(H) is `H_H` on graded programmes** of height at most `H` (row 14 of Table 5 of
Theorem 7.12, RES-082, with Definition 7.2, RES-072, of Paper IV at main 1bc4e5e9). -/
theorem graded_satisfiesH_iff (c : Symbol) (hP : GradedProgramme P R) {H : Nat}
    (hH : HeightsAtMost P R H) : SatisfiesH P R ↔ SatisfiesHeight P R H :=
  ⟨graded_satisfiesHeight c hP hH, SatisfiesHeight.satisfiesH⟩

/-- **Row 14's bound** (Theorem 7.12, RES-082, row 14 of its Table 5, with Definition 7.2,
RES-072, of Paper IV at main 1bc4e5e9, being placed in Paper IV Section 7 with Proposition
"Graded clauses"): a finite graded programme satisfies (H) on `R` exactly when it satisfies
`H_h`, for `h := hgt(P)`. -/
theorem graded_satisfiesH_iff_hgt [Fintype ι] (c : Symbol) (hP : GradedProgramme P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (hgt P R) :=
  graded_satisfiesH_iff c hP height_le_hgt

/-- **(H) implies `UH` on finite graded programmes** (Definition 7.2, RES-072, of Paper IV at
main 1bc4e5e9, with row 14 of Table 5 of Theorem 7.12, RES-082). -/
theorem graded_uniformHeight [Fintype ι] (c : Symbol) (hP : GradedProgramme P R)
    (h : SatisfiesH P R) : UniformHeight P R :=
  ⟨hgt P R, (graded_satisfiesH_iff_hgt c hP).mp h⟩

end Matchings
end Contraction
