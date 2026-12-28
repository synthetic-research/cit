import TranscendentalSyntaxMathlib.Width.MatchingContraction
import TranscendentalSyntaxMathlib.Width.PartnerSetPumping
import TranscendentalSyntaxMathlib.Width.RouteHeights

/-!
# Heights through the contraction

The step from the decorations back to `P` in the proof of the third sentence of Proposition
7.15(1) "Contraction" (RES-083) of Paper IV (Resources), Section 7.8 ("Reductions"), Appendix A.6:
"a unifier within height `2|P^dec|` of the decorated equations ... gives a unifier of the original
matching within height `d := 2|P^dec| + h′`, where `h′` is the largest height of an argument after
the unifier of its component". Here: when every shape and every pairing is solvable, `H_d` for the
decorations and the decorated pairs gives `H_{h + d}` for `P`, where `h` bounds the heights of the
arguments on `R` of the shapes after their unifiers (`satisfiesHeight_of_contraction`).

* **Re-grounding** (`exists_solves_contracted`): a ground unifier within height `d` of the
  contraction of a connected matching, read on the decorations (`contractedShapes`), keeps solving
  it when the variables outside its arguments on `R` are sent to a symbol, and then all its values
  have height at most `d`. It solves the contraction read on the staged programme too.
* **Through the expansion** (`hasGroundUnifier_of_contraction`): on the copy of a shape, the
  unifier of the expansion is the shape's principal unifier followed by that substitution
  (`Staging.expandSubst`, `Staging.itemWith_copy`), and the matching is isomorphic to the
  expansion of its contraction (`Staging.ByLinks.Contraction.iso`). So an argument on `R` of the
  matching is an argument of its shape after the shape's unifier, of height at most `h`, under
  values of height at most `d`: its height is at most `h + d`. Sending the variables left to a
  symbol makes the unifier ground and keeps the heights.
* **All matchings** (`satisfiesHeight_of_contraction`): the connected ones suffice
  (`satisfiesHeight_of_connected`).

Readings:
* The proof's `h′` is the largest height of an argument after the unifier of its component. Here
  `h` is any bound on the heights of the arguments on `R` of the shapes after their principal
  unifiers (`Staging.pieceUnifier`), over all shapes, at linked occurrences too, since `H_d` bounds
  every argument on `R` of every instance.
* The proof's `2|P^dec|` is the height of the unifier of the decorated equations; here it is any
  `d` for which the decorations satisfy `H_d` for the decorated pairs. Row 4 for the decorated
  pairs (`Width/PartnerSetPumping.lean`) gives `d = 2|P^dec|` when the arguments at the decorated
  pairs are linear.

Uses, from the core: `Clause`, `Term`, `Interaction` with `literal`, `argument`, `equations`,
`links`, `instances`, `endpoints`, `Admissible` and `Solvable`, `Interaction.argument_eq_some`,
`Interaction.solves_equations_iff`, `Interaction.equations_reindex`,
`Interaction.literal_reindex`, `Interaction.inst_lt_of_literal_eq_some`,
`Interaction.Iso.toFun`, `Interaction.Iso.literal_relabel`, `Interaction.Iso.solves_rename`,
`Interaction.Iso.toFun_lt`, `Occurrence` with `inst` and `pos`, `Occurrence.relabel`, `Literal`
with `arg` and `symbol`, `Literal.Complementary`, `Item.literal`, `Item.literal.inj`, `slot`,
`renameSlots`, `renameSlots_slot`, `Term.rename`, `Term.subst`, `Term.Absent`,
`Term.subst_congr_of_absent`, `Term.subst_rename`, `Term.subst_comp`, `FiniteUnification.Solves`,
`FiniteUnification.Solves.compose`, `FiniteUnification.compose`, `ProtectedFork.height`; from
`Staging`: `staged`, `direct`, `expand`, `offset`, `width_inr`, `exists_block`,
`literal_expand_inr`, `pieceUnifier`, `principal_pieceUnifier`, `Compatible`, `expandSubst`,
`compatible_expandSubst`, `solves_expand`, `itemWith_copy`, `itemWith_of_literal`,
`ByLinks.Contraction.contracted`, `ByLinks.Contraction.iso` and
`ByLinks.Contraction.exists_item_contracted`. From this package: `Width/MatchingContraction.lean`
(`contraction`, `contractedShapes`, `reindex_contractedShapes`, `isMatchingFor_contractedShapes`,
`toDirect`, `length_toDirect`, `admissible_toDirect`), `Width/Decorations.lean` (`Shape`,
`decorations`, `decoratedPairs`, `pairing`, `shape_inst_lt`), `Width/PartnerSetPumping.lean`
(`SatisfiesHeightFor`), `Width/PartnerSetMatchings.lean` (`IsMatchingFor` with the field
`matching`), `Width/RouteHeights.lean` (`satisfiesHeight_of_connected`), `Width/Cells.lean`
(`HasGroundUnifier`),
`Width/Matchings.lean` (`IsMatching` with the field `partners`, `SatisfiesHeight`,
`admissible_iff`), `Unification/CutHeights.lean` (`Unifiers.height_value_le`,
`Unifiers.height_subst_le_add`) and `Unification/UnifierHeight.lean`
(`Unifiers.height_subst_symbol`, `Unifiers.absent_subst_symbol`). From Mathlib: `LE.le.trans`.
From Lean's library, besides its types with their constructors and fields and the rules of
equality and of the connectives: `Empty.elim`, `List.length`, `Option.some.inj`, `Nat.zero_le`
and `Nat.add_le_add_right`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification ProtectedFork

universe u v

variable {ι : Type u} {Symbol : Type v} [DecidableEq Symbol]
  {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}
  {Γ : TranscendentalSyntax.Interaction ι}

/-- **Re-grounding a unifier of the contraction** (Appendix A.6, proof of Proposition 7.15(1),
RES-083): when the contraction of a connected matching `Γ`, read on the decorations, is a matching
with a ground unifier within height `d`, the contraction read on the staged programme has a unifier
all of whose values have height at most `d`. It keeps the values of the variables of the arguments
on `R`, and sends the other variables to the symbol `c`. -/
theorem exists_solves_contracted (c : Symbol) {d : Nat} (hΓ : Γ.Admissible P R)
    (hm : IsMatching (decorations P R I) R (contractedShapes I hΓ))
    (hH : HasGroundUnifier (decorations P R I) R (contractedShapes I hΓ) d) :
    ∃ ν : Nat → Term Symbol,
      Solves ((contraction I hΓ).contracted.equations
        (Staging.staged Empty.elim P Subtype.val)) ν ∧ ∀ y, height (ν y) ≤ d := by
  classical
  obtain ⟨σ, hσ, -, hh⟩ := hH
  -- the variables of the arguments on `R` keep their values, the others go to `c`
  obtain ⟨ν, hνσ, hνd⟩ : ∃ ν : Nat → Term Symbol,
      (∀ (o : Occurrence) (a : Literal Symbol) (v : Nat),
        (contractedShapes I hΓ).literal (decorations P R I) o = some a → R a.symbol →
          ¬ Term.Absent v (a.arg.rename (slot o.inst)) → ν v = σ v) ∧
      ∀ y, height (ν y) ≤ d := by
    let OnR : Nat → Prop := fun v => ∃ (o : Occurrence) (a : Literal Symbol),
      (contractedShapes I hΓ).literal (decorations P R I) o = some a ∧ R a.symbol ∧
        ¬ Term.Absent v (a.arg.rename (slot o.inst))
    refine ⟨fun v => if OnR v then σ v else .symbol c, fun o a v ho hR hv => ?_, fun v => ?_⟩
    · have hv' : OnR v := ⟨o, a, ho, hR, hv⟩
      simp only [hv', ↓reduceIte]
    · by_cases hv : OnR v
      · simp only [hv, ↓reduceIte]
        obtain ⟨o, a, ho, hR, hva⟩ := hv
        exact (Unifiers.height_value_le hva).trans (hh o a ho hR)
      · simp only [hv, ↓reduceIte]
        exact Nat.zero_le d
  refine ⟨ν, ?_, hνd⟩
  rw [← reindex_contractedShapes hΓ, Interaction.equations_reindex
    (Q := Staging.staged Empty.elim P Subtype.val) (e := Sum.inr) (P := decorations P R I)
    (fun _ => rfl)]
  refine Interaction.solves_equations_iff.2 fun l hl s t hs ht => ?_
  obtain ⟨a, b, ha, hb, hR, hc⟩ := hm.partners l hl
  obtain ⟨a', ha', rfl⟩ := Interaction.argument_eq_some.1 hs
  obtain ⟨b', hb', rfl⟩ := Interaction.argument_eq_some.1 ht
  obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
  obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hb)
  rw [Term.subst_congr_of_absent (t := a'.arg.rename (slot l.1.inst)) (σ := σ)
      fun v hv => hνσ l.1 a' v ha' hR hv,
    Term.subst_congr_of_absent (t := b'.arg.rename (slot l.2.inst)) (σ := σ)
      fun v hv => hνσ l.2 b' v hb' (hc.2.1 ▸ hR) hv]
  exact Interaction.solves_equations_iff.1 hσ l hl _ _ hs ht

/-- **The contraction gives the heights** (Appendix A.6, proof of Proposition 7.15(1), RES-083):
let every shape and every pairing be solvable, let the decorations satisfy `H_d` for the decorated
pairs, and let `h` bound the heights of the arguments on `R` of the shapes after their unifiers.
Then every connected matching of `P` on `R` has a ground unifier within height `h + d`. The symbol
`c` plays the paper's `nil`. -/
theorem hasGroundUnifier_of_contraction (c : Symbol) {d h : Nat}
    (hshape : ∀ k : Shape P R I, k.1.Solvable P)
    (hpair : ∀ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') →
      (pairing k k' p p').Solvable (decorations P R I))
    (hH : SatisfiesHeightFor (decorations P R I) R (decoratedPairs P R I) d)
    (hh : ∀ (k : Shape P R I) (u : Occurrence) (a : Literal Symbol), k.1.literal P u = some a →
      R a.symbol →
        height ((a.arg.rename (slot u.inst)).subst (Staging.pieceUnifier P Subtype.val k)) ≤ h)
    (hΓ : Γ.Admissible P R) : HasGroundUnifier P R Γ (h + d) := by
  have hδ := admissible_toDirect hΓ
  have hrepv : ∀ k : Shape P R I, ∀ u ∈ k.1.endpoints, u.inst < k.1.instances.length :=
    fun k _ hu => shape_inst_lt k hu
  have hM := isMatchingFor_contractedShapes hpair hΓ
  obtain ⟨ν, hν, hνd⟩ := exists_solves_contracted c hΓ hM.matching (hH _ hM)
  set ε := (contraction I hΓ).contracted with hε
  set ρ := Staging.expandSubst P Subtype.val ε ν with hρdef
  set e := (contraction I hΓ).iso hδ hrepv with he
  have hc : Staging.Compatible P Subtype.val ε ν ρ := Staging.compatible_expandSubst ε ν
  -- the expansion of the contraction is solved, and so is `Γ`, its isomorphic copy
  have hρ := Staging.solves_expand (Ψ' := Empty.elim) hc
    ((contraction I hΓ).exists_item_contracted hδ)
    (fun k => (Staging.principal_pieceUnifier (hshape k)).1) hrepv hν
  have hσ := e.solves_rename (Staging.direct Empty.elim P) hρ
  rw [Interaction.equations_reindex (Q := Staging.direct Empty.elim P) (e := Sum.inr) (P := P)
    (fun _ => rfl)] at hσ
  refine ⟨compose (fun v => ρ (renameSlots e.toFun v)) fun _ => .symbol c, hσ.compose _,
    fun x y => Unifiers.absent_subst_symbol c y _, fun o a ha hR => ?_⟩
  -- the block of the expansion that holds the image of `o`, a copy of a shape `k`
  have ho : o.inst < (toDirect Γ).instances.length := by
    rw [length_toDirect]
    exact Interaction.inst_lt_of_literal_eq_some ha
  obtain ⟨n, s, hs, m, hm, hN⟩ := Staging.exists_block (e.toFun_lt _ ho)
  rcases s with z | k
  · exact z.elim
  rw [Staging.width_inr] at hm
  have hocc : o.relabel e.toFun =
      (⟨m, o.pos⟩ : Occurrence).relabel (Staging.offset Subtype.val ε n + ·) := by
    simp only [Occurrence.relabel, hN, hε]
  have hlit : (Staging.expand P Subtype.val ε).literal (Staging.direct Empty.elim P)
      ((⟨m, o.pos⟩ : Occurrence).relabel (Staging.offset Subtype.val ε n + ·)) = some a := by
    rw [← hocc, e.literal_relabel _ ho, Interaction.literal_reindex
      (Q := Staging.direct Empty.elim P) (e := Sum.inr) (P := P) (fun _ => rfl), ha]
  have hk : k.1.literal P ⟨m, o.pos⟩ = some a := by
    rw [← Staging.literal_expand_inr (Ψ' := Empty.elim) hs hm]
    exact hlit
  -- the argument of `o` is the argument of the shape after its unifier, then `ν`
  have hitem := Staging.itemWith_copy (Ψ' := Empty.elim) hc hs (u := ⟨m, o.pos⟩) hm
  rw [Staging.itemWith_of_literal hlit, Staging.itemWith_of_literal hk] at hitem
  have harg : a.arg.subst (fun y => ρ (slot (Staging.offset Subtype.val ε n + m) y)) =
      a.arg.subst (fun y =>
        (Staging.pieceUnifier P Subtype.val k (slot m y)).subst fun y => ν (slot n y)) :=
    congrArg Literal.arg (Item.literal.inj (Option.some.inj hitem))
  calc height ((a.arg.rename (slot o.inst)).subst
        (compose (fun v => ρ (renameSlots e.toFun v)) fun _ => Term.symbol c))
      = height ((a.arg.rename (slot o.inst)).subst fun v => ρ (renameSlots e.toFun v)) :=
        (congrArg height (Term.subst_comp _ (fun _ => Term.symbol c) _).symm).trans
          (Unifiers.height_subst_symbol c _)
    _ = height (a.arg.subst fun y => ρ (slot (Staging.offset Subtype.val ε n + m) y)) := by
        rw [Term.subst_rename]
        simp only [renameSlots_slot, hN, hε]
    _ = height (((a.arg.rename (slot m)).subst (Staging.pieceUnifier P Subtype.val k)).subst
          fun y => ν (slot n y)) := by
        rw [harg, Term.subst_rename, Term.subst_comp]
    _ ≤ height ((a.arg.rename (slot m)).subst (Staging.pieceUnifier P Subtype.val k)) + d :=
        Unifiers.height_subst_le_add (fun y => hνd (slot n y)) _
    _ ≤ h + d := Nat.add_le_add_right (hh k ⟨m, o.pos⟩ a hk hR) d

/-- **`H_{h + d}` from the decorations** (Appendix A.6, proof of Proposition 7.15(1), RES-083):
when every shape and every pairing is solvable, the decorations satisfy `H_d` for the decorated
pairs, and `h` bounds the heights of the arguments on `R` of the shapes after their unifiers, `P`
satisfies `H_{h + d}` on `R`. The symbol `c` plays the paper's `nil`. -/
theorem satisfiesHeight_of_contraction (c : Symbol) {d h : Nat}
    (hshape : ∀ k : Shape P R I, k.1.Solvable P)
    (hpair : ∀ (k k' : Shape P R I) (p p' : Nat), decoratedPairs P R I (k, p) (k', p') →
      (pairing k k' p p').Solvable (decorations P R I))
    (hH : SatisfiesHeightFor (decorations P R I) R (decoratedPairs P R I) d)
    (hh : ∀ (k : Shape P R I) (u : Occurrence) (a : Literal Symbol), k.1.literal P u = some a →
      R a.symbol →
        height ((a.arg.rename (slot u.inst)).subst (Staging.pieceUnifier P Subtype.val k)) ≤ h) :
    SatisfiesHeight P R (h + d) :=
  satisfiesHeight_of_connected c fun _ hM hC =>
    hasGroundUnifier_of_contraction c hshape hpair hH hh (admissible_iff.2 ⟨hM, hC⟩)

end Matchings
end Contraction
