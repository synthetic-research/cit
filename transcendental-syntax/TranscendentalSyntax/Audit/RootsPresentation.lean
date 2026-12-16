import TranscendentalSyntax.Examples.Tests.Presentations
import TranscendentalSyntax.Audit.PrintedRoots

/-!
# ⊥R as printed depends on the presentation

`Examples/Tests/Presentations.lean` gives two presentations of one programme, clause by clause variants
of each other (`Presentations.variant_presentations`),

  `Ψa = [a(X), +d(X)] + [+e(X), f(X)]` and `Ψb = [a(X), +d(X)] + [+e(Y), f(Y)]`,

each tested against `T = [−d(X), −e(X)]`, with every symbol selected and structural maximality. For
both, the union has exactly one class, whose resolvent is a variant of `[a(X), f(X)]`
(`Presentations.oneClassWith`), and ⊥1 holds (`Presentations.orthogonal_oneClass`). A list that
names the clauses with terms names `[a(X), +d(X)]` and `[+e(Y), f(Y)]`
(`Presentations.mem_of_listsTerms`). A variant of the resolvent is, up to order, `a(t)` and `f(t)`
for one term `t` (`Presentations.SharedArgument`).

* **⊥R with the roots as printed tells the two presentations apart**
  (`Presentations.printed_distinguishes`). Over `[a(X), +d(X)]` then `[+e(X), f(X)]`, the printed
  roots of `Ψa + T` are `[a(X), f(X)]` (`Presentations.printedRoots_a`), so `Ψa ⊥R T` holds, on
  counts (`Presentations.orthogonal_printedRoots_a`) and so on sets
  (`Presentations.orthogonal_printedRootsSets_a`). Over any list, the printed roots of `Ψb + T`
  contain `a(X)` and `f(Y)`, so they are not of that form
  (`Presentations.not_sharedArgument_printedRoots_b`), and `Ψb ⊥R T` fails, on sets
  (`Presentations.not_orthogonal_printedRootsSets_b`) and so on counts
  (`Presentations.not_orthogonal_printedRoots_b`).
* **⊥R with the roots renamed apart fails for both** (`Presentations.not_orthogonal_rootsSets`,
  `Presentations.not_orthogonal_roots`): the clauses at two positions `n ≠ m` of the list give the
  roots `a(X)` renamed by `slot n` and `f(Y)` renamed by `slot m`, whose variables differ
  (`Presentations.not_sharedArgument_roots`).
* **Only the printed roots see the presentation.** Over any list, the roots renamed apart of
  `Ψa + T` and of `Ψb + T` are variants (`Presentations.variant_roots_presentations`, by
  `variant_roots`), while over the clauses with terms their printed roots, `[a(X), f(X)]` and
  `[a(X), f(Y)]`, are not (`Presentations.not_variant_printedRoots`).

The terms `a(X)` and `f(Y)` have variables, so the agreement of the two readings on ground terms
(`Orthogonal.printedRoots_iff_roots`) does not apply.

Sources. ES2022, Definition 5.1 (⊥R), read with the roots renamed apart (`Sources/Tests/Roots.lean`) and
as printed (`Audit/PrintedRoots.lean`). ES2022 takes each star up to renaming of its variables
(Section 2.1), so `Ψa` and `Ψb` present one constellation. The example and the reading as printed
are the old library's (`Calibration/RootsOrthogonalityExamples.lean`, at the archive tag
`pre-reconstruction`: `Ψa_orthogonalRoots`, `Ψb_not_orthogonalRoots`, `orthogonalOne_both`), there
on ES2022's constellations with the colours `{±d, ±e}` selected; the failure of the renamed-apart
reading is not in the old library.
-/

namespace TranscendentalSyntax

namespace Examples

namespace Presentations

/-- **One class, whose resolvent is a variant of `[a(X), f(X)]`**, for both presentations. -/
theorem oneClassWith (y : Nat) : Execution.OneClassWith (U y) all .maximal (af (.var 0)) :=
  Execution.oneClassWith_of_oneClass (oneClass y) (path_accepted y) (variant_resolvent_path y)

/-- The clauses with terms, `[a(X), +d(X)]` then `[+e(Y), f(Y)]`. -/
def termsList : List (Idx ⊕ Unit) :=
  [.inl .p, .inl .q]

theorem listsTerms (y : Nat) : ListsTerms (U y) termsList where
  nodup := by decide
  mem i h := by
    rcases i with (_ | _) | ⟨⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact absurd rfl h

theorem a_mem_terms (y : Nat) : .term (app .a (.var 0)) ∈ (U y (.inl .p)).terms := by
  simp [U, Ψ, Clause.terms, Item.isTerm]

theorem f_mem_terms (y : Nat) : .term (app .f (.var y)) ∈ (U y (.inl .q)).terms := by
  simp [U, Ψ, Clause.terms, Item.isTerm]

/-- A list that names the clauses with terms names both clauses of the presentation. -/
theorem mem_of_listsTerms {y : Nat} {L : List (Idx ⊕ Unit)} (hL : ListsTerms (U y) L) :
    Sum.inl Idx.p ∈ L ∧ Sum.inl Idx.q ∈ L :=
  ⟨hL.mem _ (List.ne_nil_of_mem (a_mem_terms y)), hL.mem _ (List.ne_nil_of_mem (f_mem_terms y))⟩

/-! ## The roots as printed -/

/-- The printed roots of `Ψa + T` are `[a(X), f(X)]`. -/
theorem printedRoots_a : printedRoots (U 0) termsList = af (.var 0) :=
  rfl

/-- **`Ψa ⊥R T` as printed, on counts.** -/
theorem orthogonal_printedRoots_a : Orthogonal.PrintedRoots Ψa T all .maximal :=
  ⟨termsList, listsTerms 0, printedRoots_a ▸ oneClassWith 0⟩

/-- **`Ψa ⊥R T` as printed, on sets.** -/
theorem orthogonal_printedRootsSets_a : Orthogonal.PrintedRootsSets Ψa T all .maximal :=
  orthogonal_printedRoots_a.sets

/-- The printed roots of `Ψb + T` contain `a(X)` and `f(Y)`. -/
theorem not_sharedArgument_printedRoots_b {L : List (Idx ⊕ Unit)} (hL : ListsTerms (U 1) L) :
    ¬ SharedArgument (printedRoots (U 1) L) := by
  obtain ⟨hp, hq⟩ := mem_of_listsTerms hL
  exact not_sharedArgument_of_mem (mem_printedRoots.2 ⟨_, hp, a_mem_terms 1⟩)
    (mem_printedRoots.2 ⟨_, hq, f_mem_terms 1⟩) (by decide)

/-- **`Ψb ⊥R T` fails as printed, on sets.** -/
theorem not_orthogonal_printedRootsSets_b : ¬ Orthogonal.PrintedRootsSets Ψb T all .maximal := by
  rintro ⟨L, hL, -, hres⟩
  exact not_sharedArgument_printedRoots_b hL
    ((sharedArgument_resolvent_path 1).of_variant (hres _ (path_accepted 1)))

/-- **`Ψb ⊥R T` fails as printed, on counts.** -/
theorem not_orthogonal_printedRoots_b : ¬ Orthogonal.PrintedRoots Ψb T all .maximal :=
  fun h => not_orthogonal_printedRootsSets_b h.sets

/-- **⊥R as printed tells apart two presentations of one programme**: `Ψa` and `Ψb` are clause by
clause variants, `Ψa ⊥R T` holds on counts, and `Ψb ⊥R T` fails on sets. -/
theorem printed_distinguishes :
    (∀ i, Clause.Variant (Ψa i) (Ψb i)) ∧ Orthogonal.PrintedRoots Ψa T all .maximal ∧
      ¬ Orthogonal.PrintedRootsSets Ψb T all .maximal :=
  ⟨variant_presentations, orthogonal_printedRoots_a, not_orthogonal_printedRootsSets_b⟩

/-! ## The roots renamed apart -/

/-- The roots of `Ψ y + T` contain `a(X)` and `f(Y)` renamed apart. -/
theorem not_sharedArgument_roots {y : Nat} {L : List (Idx ⊕ Unit)} (hL : ListsTerms (U y) L) :
    ¬ SharedArgument (roots (U y) L) := by
  obtain ⟨hp, hq⟩ := mem_of_listsTerms hL
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hq
  have hnm : n ≠ m := by
    rintro rfl
    rw [hn] at hm
    cases hm
  exact not_sharedArgument_of_mem (t₁ := .var (slot n 0)) (t₂ := .var (slot m y))
    (mem_roots hn (a_mem_terms y)) (mem_roots hm (f_mem_terms y))
    fun h => hnm (slot_injective (Term.var.inj h)).1

/-- **⊥R renamed apart fails for both presentations, on sets.** -/
theorem not_orthogonal_rootsSets (y : Nat) : ¬ Orthogonal.RootsSets (Ψ y) T all .maximal := by
  rintro ⟨L, hL, -, hres⟩
  exact not_sharedArgument_roots hL
    ((sharedArgument_resolvent_path y).of_variant (hres _ (path_accepted y)))

/-- **⊥R renamed apart fails for both presentations, on counts.** -/
theorem not_orthogonal_roots (y : Nat) : ¬ Orthogonal.Roots (Ψ y) T all .maximal :=
  fun h => not_orthogonal_rootsSets y h.sets

/-! ## Which roots see the presentation -/

/-- **The roots renamed apart do not see the presentation**: over any list, the roots of `Ψa + T`
and of `Ψb + T` are variants. -/
theorem variant_roots_presentations (L : List (Idx ⊕ Unit)) :
    Clause.Variant (roots (U 0) L) (roots (U 1) L) :=
  variant_roots (fun | .inl i => variant_Ψ 0 1 i | .inr () => Clause.Variant.refl _) L

/-- **The printed roots do**: over `[a(X), +d(X)]` then `[+e(Y), f(Y)]`, the printed roots of
`Ψa + T` and of `Ψb + T`, `[a(X), f(X)]` and `[a(X), f(Y)]`, are not variants. -/
theorem not_variant_printedRoots :
    ¬ Clause.Variant (printedRoots (U 0) termsList) (printedRoots (U 1) termsList) := fun hv =>
  not_sharedArgument_printedRoots_b (listsTerms 1)
    (SharedArgument.of_variant ⟨.var 0, by rw [printedRoots_a]⟩ hv)

end Presentations

end Examples

end TranscendentalSyntax
