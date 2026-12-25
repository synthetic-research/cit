-- The import check reads `Term.eq_var_of_subst_eq_var`, used below, as an equation lemma of
-- `Term`, by its prefix `eq_`; the marker keeps the import that defines it.
import TranscendentalSyntax.Interactions.VariableArguments -- import-check: keep
import TranscendentalSyntaxMathlib.Width.VariablesOrGround

/-!
# Row 13: shallow arguments

Row 13 ("shallow arguments") of Table 5 of Theorem 7.12 (RES-082) of Paper IV (Resources),
Section 7.7: each index with a position on `R` has exactly two, the negative and the positive
literal of one symbol `b`, the same for all indices, and each argument on `R` is a variable, a
ground term, or a pair of two terms that are each a variable or a ground term. Its bound is
`h := hgt(P)`: such a programme satisfies (H) on `R` exactly when it satisfies `H_h`.

The proof goes through row 15. The flows of a programme of row 13 are shift-graded, as the
variables of an argument all sit at depth `0` or all at depth `1`
(`OneSymbol.shiftGradedOn_of_shallowArguments`). By Theorem 7.26(2) (RES-139, "Shift-graded
clauses"), (H) then implies `H_M` for the largest height `M` of an argument of the flow of a word
(`OneSymbol.shiftGraded_satisfiesHeight_iff_words`), and under (H) that height is at most `h`:

* **Shallow terms** (`ShallowSide`, `Shallow`): the paper's `𝒜`, here the variables and the ground
  terms of height less than `h`, and its shallow terms, here the terms of `𝒜`, the ground terms of
  height at most `h` and, when `1 ≤ h`, the pairs of two terms of `𝒜`. They have height at most
  `h` (`Shallow.height_le`), and substitutions with values in `𝒜` keep them (`Shallow.subst`), so
  renamings do (`Shallow.of_variant`).
* **Unifiers with values in `𝒜`** (`shallowSide_values_of_derivation`,
  `exists_principal_shallowSide`): equations between terms of `𝒜` that have a unifier have a
  principal one with its values in `𝒜`, the one that the core's total unifier finds.
* **The case of a variable of Lemma "No nesting"** (`eq_var_or_absent_of_closes`): if `u ≐ x` has
  a unifier, then `u` is `x` or `x` does not occur in `u`.
* **Flows of routes** (`exists_principal_shallow_step`, `shallow_of_flowOf_pathOf`,
  `OneSymbol.shallow_of_flowOf`): the three cases of the printed proof, by induction on the words;
  a variable at the end of a flow makes a closed route (`OneSymbol.closes_of_right_var`,
  `OneSymbol.closes_of_left_var`), whose flow closes under (H).
* **The bound** (`OneSymbol.shallow_satisfiesH_iff_hgt`, `ShallowProgramme.satisfiesH_iff_hgt`).
* **The decision** (`isShallowArgument`, `shallowArgumentsB`, `shallowDecision`,
  `shallowDecisionOn` and their lemmas): whether `P` lies in row 13 and, when it does, whether it
  satisfies (H), by the decision of row 15 (`hDecision`).

The printed proof (Appendix A.6, "Rows 1, 3 and 13") takes `𝒜` and the shallow terms from the
finite sets `G_0` of the ground arguments on `R` and `G_1` of the ground proper subterms of the
arguments on `R`, and bounds the terms that the links of a path carry in its paragraph "Values",
for Lemma "Heights along words"; here heights stand for those sets, and Theorem 7.26(2) stands
for that lemma. The finiteness of `G_0` and `G_1` serves the polynomial cost of the printed
decision by triples, which is not formalised: the decision here is that of row 15. Lemma "No
nesting" for an address other than the root is not formalised.

Uses, from the core: `Term` with `subst`, `subst_id`, `single`, `single_self`, `single_other`,
`subst_congr_of_absent`, `Absent`, `eq_var_of_subst_eq_var`; `FiniteUnification.Solves`,
`Principal`, `compose`,
`transform`, `Derivation`, `Derivation.principal`, `principal_empty`, `principal_reflexive`,
`principal_flip`, `principal_pair`, `principal_eliminate`, `solves_cons_iff`;
`TotalExecutableUnifier.solve`; `UnificationObstructions.occurs_no_fixed_point`,
`occurs_iff_not_absent`; `GroundBasis.Instance`, `Variant`; `ProtectedFork.height`. From this
package: `Width/ShiftGradedFlows.lean` (`IsShiftGraded`), `Width/GradedFlows.lean` (`PlaceAt`,
`not_absent_of_placeAt`), `Width/Potential.lean` (`Residuals.renames_of_mutual`),
`Width/RenamingApart.lean` (`renameAt`, `apartFrom`, `freshScopes_apartFrom`,
`renamed_apartFrom`, `realizes_of_renamed`, `principal_of_realizes`, `variant_renameAt`),
`Width/SharedValues.lean` (`FlowOf`, `flowOf_product`, `variant_of_flowOf`,
`exists_flowOf_of_realizes`, `realizes_of_flowOf`, `instance_last`, `pathOf`),
`Width/DisjointProducts.lean` (`realizes_one_iff`, `variant_left`, `variant_right`),
`Width/DisjointFlows.lean` (`realizes_appendPath`), `Width/ClosingRotation.lean` (`Closes`,
`closes_iff_of_flowOf`, `closes_of_variant`, `flowCloses_iff`), `Width/ProgrammeWords.lean`
(`pathOfWord`, `pathOfWord_append`, `last_pathOfWord`, `flowOf_appendPath_iff`, `IsClosedRoute`,
`isRoute_of_realizes`), `Width/RouteFlows.lean` (`OneSymbol`, `OneSymbol.satisfiesH_iff_routes`),
`Width/ShiftGradedClauses.lean` (`ShiftGradedOn`, `mem_of_literalAt`),
`Width/ShiftGradedHeights.lean` (`OneSymbol.shiftGraded_satisfiesHeight_iff_words`),
`Width/OneSymbolData.lean` (`IsOneSymbol`, `IsShiftGradedOneSymbol`),
`Width/ShiftGradedHypothesis.lean` (`hDecision`, `hDecision_eq_none_iff`,
`hDecision_eq_some_iff`, `IndexList`, `satisfiesHeight_of_forall_not_hasPosition`),
`Width/HeightDecision.lean` (`subst_of_ground`), `Width/GroundRoutes.lean` (`GroundWithin`),
`Width/Matchings.lean` (`SatisfiesH`,
`SatisfiesHeight`, `hgt`, `height_le_hgt`), `Width/GradedDecision.lean` (`argumentsOnR`,
`mem_argumentsOnR`) and `Width/VariablesOrGround.lean` (`isVariableOrGround`,
`isVariableOrGround_iff`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath FiniteUnification GroundBasis GradedFlows ProtectedFork

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## The row -/

/-- A **shallow argument** (row 13 of Table 5 of Theorem 7.12, RES-082): a variable, a ground
term, or a pair of two terms that are each a variable or a ground term. -/
def ShallowArgument (t : Term Symbol) : Prop :=
  ((∃ y, t = .var y) ∨ ∀ y, Term.Absent y t) ∨
    ∃ t₁ t₂, t = .pair t₁ t₂ ∧ ((∃ y, t₁ = .var y) ∨ ∀ y, Term.Absent y t₁) ∧
      ((∃ y, t₂ = .var y) ∨ ∀ y, Term.Absent y t₂)

/-- **The arguments of row 13**: every argument on `R` is a shallow argument. -/
def ShallowArguments (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∀ (i : ι) (a : Literal Symbol), Item.literal a ∈ P i → R a.symbol → ShallowArgument a.arg

/-- **Row 13 of Table 5** ("shallow arguments", Theorem 7.12, RES-082): `P` is a one-symbol
programme on `R`, or no index has a position on `R`, and every argument on `R` is a shallow
argument. -/
def ShallowProgramme (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  (IsOneSymbol P R ∨ ∀ i, ¬ HasPosition P R i) ∧ ShallowArguments P R

/-- The places of the variables of a shallow argument all have one depth: `0` in a variable, `1`
in a pair. -/
theorem ShallowArgument.exists_depth {t : Term Symbol} (h : ShallowArgument t) :
    ∃ d : Nat, ∀ x i, PlaceAt x i 0 t → i = d := by
  have side : ∀ {s : Term Symbol}, ((∃ y, s = .var y) ∨ ∀ y, Term.Absent y s) →
      ∀ {x i : Nat} (k : Nat), PlaceAt x i k s → i = k := by
    intro s hs x i k hp
    rcases hs with ⟨y, rfl⟩ | hg
    · exact hp.2.symm
    · exact absurd (hg x) (not_absent_of_placeAt hp)
  rcases h with h | ⟨t₁, t₂, rfl, h₁, h₂⟩
  · exact ⟨0, fun x i hp => side h 0 hp⟩
  · refine ⟨1, fun x i hp => ?_⟩
    rcases hp with hp | hp
    · exact side h₁ 1 hp
    · exact side h₂ 1 hp

/-- **Shallow arguments make a shift-graded flow**: with the depth `d` of the places in `a` and
`e` of those in `b`, the flow `[a, b]` is shift-graded with the shift `e - d`. -/
theorem ShallowArgument.isShiftGraded {a b : Term Symbol} (ha : ShallowArgument a)
    (hb : ShallowArgument b) : IsShiftGraded a b := by
  obtain ⟨d, hd⟩ := ha.exists_depth
  obtain ⟨e, he⟩ := hb.exists_depth
  refine ⟨(e : Int) - d, fun x i j hi hj => ?_, fun x i j hi hj => ?_, fun x i j hi hj => ?_⟩
  · rw [hd x i hi, hd x j hj]
  · rw [he x i hi, he x j hj]
  · rw [hd x i hi, he x j hj]
    omega

section OneSymbol

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **Row 13 lies in row 15**: the flows of a one-symbol programme whose arguments on `R` are
shallow are shift-graded. -/
theorem OneSymbol.shiftGradedOn_of_shallowArguments (hP : OneSymbol P R b E negAt posAt)
    (hs : ShallowArguments P R) : ShiftGradedOn P R E := fun j hj =>
  (hs j _ (mem_of_literalAt (hP.neg j hj)) hP.mem).isShiftGraded
    (hs j _ (mem_of_literalAt (hP.pos j hj)) hP.mem)

end OneSymbol

/-- **Row 13 lies in row 15, as classes**: a programme whose arguments on `R` are shallow is a
shift-graded one-symbol programme on `R` exactly when it is a one-symbol programme on `R`. -/
theorem ShallowArguments.isShiftGradedOneSymbol_iff {P : ι → Clause Symbol} {R : Symbol → Prop}
    (hs : ShallowArguments P R) : IsShiftGradedOneSymbol P R ↔ IsOneSymbol P R :=
  ⟨fun ⟨b, E, negAt, posAt, hP, _⟩ => ⟨b, E, negAt, posAt, hP⟩,
    fun ⟨b, E, negAt, posAt, hP⟩ =>
      ⟨b, E, negAt, posAt, hP, hP.shiftGradedOn_of_shallowArguments hs⟩⟩

/-! ## Shallow terms -/

/-- A term of the paper's `𝒜` for the bound `h` (the proof of row 13): a variable, or a ground
term of height less than `h`. The sides of shallow pairs and the values of the unifiers of the
proof lie in `𝒜`. -/
def ShallowSide (h : Nat) (s : Term Symbol) : Prop :=
  (∃ x, s = .var x) ∨ ((∀ y, Term.Absent y s) ∧ height s < h)

/-- A **shallow** term for the bound `h` (the proof of row 13): a variable, a ground term of
height at most `h`, or a pair of two terms of `𝒜`, when `1 ≤ h`. -/
def Shallow (h : Nat) (t : Term Symbol) : Prop :=
  (∃ x, t = .var x) ∨ GroundWithin h t ∨
    ∃ t₁ t₂, t = .pair t₁ t₂ ∧ ShallowSide h t₁ ∧ ShallowSide h t₂ ∧ 1 ≤ h

variable {h : Nat}

/-- A term of `𝒜` is shallow. -/
theorem ShallowSide.shallow {s : Term Symbol} (hs : ShallowSide h s) : Shallow h s :=
  hs.elim Or.inl fun hg => Or.inr (Or.inl ⟨hg.1, Nat.le_of_lt hg.2⟩)

/-- The sides of a pair of `𝒜` lie in `𝒜`. -/
theorem ShallowSide.sides {a b : Term Symbol} (hs : ShallowSide h (.pair a b)) :
    ShallowSide h a ∧ ShallowSide h b := by
  rcases hs with ⟨x, hx⟩ | ⟨hg, hh⟩
  · cases hx
  · have m₁ := Nat.le_max_left (height a) (height b)
    have m₂ := Nat.le_max_right (height a) (height b)
    change 1 + max (height a) (height b) < h at hh
    exact ⟨Or.inr ⟨fun y => (hg y).1, by omega⟩, Or.inr ⟨fun y => (hg y).2, by omega⟩⟩

/-- A substitution whose values on the variables of a term of `𝒜` lie in `𝒜` keeps it in `𝒜`. -/
theorem ShallowSide.subst {s : Term Symbol} {θ : Nat → Term Symbol}
    (hθ : ∀ x, ¬ Term.Absent x s → ShallowSide h (θ x)) (hs : ShallowSide h s) :
    ShallowSide h (s.subst θ) := by
  rcases hs with ⟨x, rfl⟩ | ⟨hg, hh⟩
  · exact hθ x fun hx => hx rfl
  · rw [subst_of_ground hg]
    exact Or.inr ⟨hg, hh⟩

/-- **Substitutions with values in `𝒜` keep terms shallow** (the proof of row 13): a substitution
whose values on the variables of a shallow term lie in `𝒜` keeps it shallow. -/
theorem Shallow.subst {t : Term Symbol} {θ : Nat → Term Symbol}
    (hθ : ∀ x, ¬ Term.Absent x t → ShallowSide h (θ x)) (ht : Shallow h t) :
    Shallow h (t.subst θ) := by
  rcases ht with ⟨x, rfl⟩ | ⟨hg, hh⟩ | ⟨t₁, t₂, rfl, h₁, h₂, h1⟩
  · exact (hθ x fun hx => hx rfl).shallow
  · rw [subst_of_ground hg]
    exact Or.inr (Or.inl ⟨hg, hh⟩)
  · exact Or.inr (Or.inr ⟨t₁.subst θ, t₂.subst θ, rfl,
      h₁.subst fun x hx => hθ x fun he => hx he.1,
      h₂.subst fun x hx => hθ x fun he => hx he.2, h1⟩)

/-- A shallow term that is not a variable is a symbol or a pair of two terms of `𝒜`. -/
theorem Shallow.shape {t : Term Symbol} (ht : Shallow h t) :
    (∃ x, t = .var x) ∨ (∃ s, t = .symbol s) ∨
      ∃ t₁ t₂, t = .pair t₁ t₂ ∧ ShallowSide h t₁ ∧ ShallowSide h t₂ := by
  rcases ht with hv | ⟨hg, hh⟩ | ⟨t₁, t₂, rfl, h₁, h₂, -⟩
  · exact Or.inl hv
  · cases t with
    | var x => exact ((hg x) rfl).elim
    | symbol s => exact Or.inr (Or.inl ⟨s, rfl⟩)
    | pair t₁ t₂ =>
      have m₁ := Nat.le_max_left (height t₁) (height t₂)
      have m₂ := Nat.le_max_right (height t₁) (height t₂)
      change 1 + max (height t₁) (height t₂) ≤ h at hh
      exact Or.inr (Or.inr ⟨t₁, t₂, rfl, Or.inr ⟨fun y => (hg y).1, by omega⟩,
        Or.inr ⟨fun y => (hg y).2, by omega⟩⟩)
  · exact Or.inr (Or.inr ⟨t₁, t₂, rfl, h₁, h₂⟩)

/-- **A shallow term has height at most `h`** (the proof of row 13): the terms of `𝒜` are
variables or have height less than `h`, and a pair of them arises only when `1 ≤ h`. -/
theorem Shallow.height_le {t : Term Symbol} (ht : Shallow h t) : height t ≤ h := by
  have side : ∀ {s : Term Symbol}, ShallowSide h s → height s = 0 ∨ height s < h := by
    rintro s (⟨x, rfl⟩ | ⟨-, hh⟩)
    · exact Or.inl rfl
    · exact Or.inr hh
  rcases ht with ⟨x, rfl⟩ | ⟨-, hh⟩ | ⟨t₁, t₂, rfl, h₁, h₂, h1⟩
  · exact Nat.zero_le _
  · exact hh
  · have e₁ := side h₁
    have e₂ := side h₂
    have hm : max (height t₁) (height t₂) ≤ h - 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
    show 1 + max (height t₁) (height t₂) ≤ h
    omega

/-- **Renamings keep terms shallow**: a variant of a shallow term (an instance of it of which it
is in turn an instance) is shallow. -/
theorem Shallow.of_variant {s t : Term Symbol} (hv : Variant s t) (ht : Shallow h t) :
    Shallow h s := by
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := hv
  have hr := Residuals.renames_of_mutual hρ hσ
  rw [← hρ]
  exact ht.subst fun x hx => by
    obtain ⟨y, hy⟩ := hr x hx
    rw [hy]
    exact Or.inl ⟨y, rfl⟩

/-- **A shallow argument of height at most `h` is shallow for `h`**: the ground sides of a pair
have height less than that of the pair. -/
theorem ShallowArgument.shallow {t : Term Symbol} (ht : ShallowArgument t) (hh : height t ≤ h) :
    Shallow h t := by
  rcases ht with (hv | hg) | ⟨t₁, t₂, rfl, h₁, h₂⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl ⟨hg, hh⟩)
  · have m₁ := Nat.le_max_left (height t₁) (height t₂)
    have m₂ := Nat.le_max_right (height t₁) (height t₂)
    change 1 + max (height t₁) (height t₂) ≤ h at hh
    refine Or.inr (Or.inr ⟨t₁, t₂, rfl, ?_, ?_, by omega⟩)
    · exact h₁.imp id fun hg => ⟨hg, by omega⟩
    · exact h₂.imp id fun hg => ⟨hg, by omega⟩

/-! ## Unifiers with values in `𝒜` -/

/-- **A unification derivation keeps values in `𝒜`**: a derivation from equations between terms
of `𝒜` produces a unifier with all its values in `𝒜`, as each variable that it eliminates is
bound to a side of an equation (as `RankedTerm.term_values_of_derivation` does for encoded
terms). -/
theorem shallowSide_values_of_derivation {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hder : Derivation eqs μ) :
    (∀ e ∈ eqs, ShallowSide h e.1 ∧ ShallowSide h e.2) → ∀ x, ShallowSide h (μ x) := by
  induction hder with
  | empty => exact fun _ x => Or.inl ⟨x, rfl⟩
  | reflexive t rest ih => exact fun he => ih fun e h' => he e (List.mem_cons_of_mem _ h')
  | orient t z rest ih =>
    intro he
    refine ih fun e h' => ?_
    rcases List.mem_cons.mp h' with rfl | h'
    · exact (he _ List.mem_cons_self).symm
    · exact he e (List.mem_cons_of_mem _ h')
  | pair a b c d rest ih =>
    intro he
    obtain ⟨hab, hcd⟩ := he _ List.mem_cons_self
    obtain ⟨ha, hb⟩ := ShallowSide.sides hab
    obtain ⟨hc, hd⟩ := ShallowSide.sides hcd
    refine ih fun e h' => ?_
    rcases List.mem_cons.mp h' with rfl | h'
    · exact ⟨ha, hc⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · exact ⟨hb, hd⟩
    · exact he e (List.mem_cons_of_mem _ h')
  | eliminate z rhs absent rest ih =>
    intro he
    have hrhs : ShallowSide h rhs := (he _ List.mem_cons_self).2
    have hpivot : ∀ x, ShallowSide h (Term.single z rhs x) := by
      intro x
      by_cases hx : x = z
      · rw [hx, Term.single_self]
        exact hrhs
      · rw [Term.single_other z x rhs hx]
        exact Or.inl ⟨x, rfl⟩
    have hν := ih fun e h' => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp h'
      exact ⟨(he e' (List.mem_cons_of_mem _ he')).1.subst fun x _ => hpivot x,
        (he e' (List.mem_cons_of_mem _ he')).2.subst fun x _ => hpivot x⟩
    exact fun x => (hpivot x).subst fun y _ => hν y

/-- **Equations between terms of `𝒜` that have a unifier have a principal one with its values in
`𝒜`**: the one that the core's total unifier finds. -/
theorem exists_principal_shallowSide {eqs : List (Equation Symbol)}
    (he : ∀ e ∈ eqs, ShallowSide h e.1 ∧ ShallowSide h e.2) (hs : ∃ ρ, Solves eqs ρ) :
    ∃ μ, Principal eqs μ ∧ ∀ x, ShallowSide h (μ x) := by
  classical
  exact match TotalExecutableUnifier.solve eqs with
  | .solved μ d => ⟨μ, d.principal, shallowSide_values_of_derivation d he⟩
  | .impossible r =>
    let ⟨ρ, hρ⟩ := hs
    absurd hρ (r ρ)

/-! ## Flows of routes -/

/-- **The case of a variable of Lemma "No nesting"** (Appendix A.6, the case of the root): if
`u ≐ x` has a unifier, for a variable `x`, then `u` is `x` or `x` does not occur in `u`. -/
theorem eq_var_or_absent_of_closes {u : Term Symbol} {x : Nat} (hc : Closes u (.var x)) :
    u = .var x ∨ Term.Absent x u := by
  by_cases hu : u = .var x
  · exact Or.inl hu
  · refine Or.inr (Classical.byContradiction fun hx => ?_)
    obtain ⟨σ, hσ⟩ := hc
    exact UnificationObstructions.occurs_no_fixed_point σ x u
      ((UnificationObstructions.occurs_iff_not_absent x u).mpr hx) hu hσ.symm

/-- A term of which a variable is an instance is a variable: the core's
`Term.eq_var_of_subst_eq_var`, with `Instance` unfolded. -/
theorem exists_var_of_instance_var {t : Term Symbol} {x : Nat} (hi : Instance (.var x) t) :
    ∃ v, t = .var v :=
  let ⟨_, hρ⟩ := hi
  Term.eq_var_of_subst_eq_var hρ

/-- Every term is an instance of a variable. -/
theorem instance_of_eq_var {t s : Term Symbol} {y : Nat} (hs : s = .var y) : Instance t s := by
  subst hs
  exact ⟨fun _ => t, rfl⟩

/-- **The step of the proof of row 13** (Appendix A.6, "Flows of routes"): let the flows `[a, b]`
and `[c, d]` have shallow arguments and no common variable, let `[a, b]` close if `b` is a
variable and `[c, d]` close if `c` is one, and let `b ≐ c` have a unifier. Then some principal
unifier `σ` of `b ≐ c` keeps `a` and `d` shallow: `{x ↦ c}` when `b` is a variable `x`, as `a` is
`x` or does not hold it; `{y ↦ b}` when `c` is a variable `y` and `b` is not; and otherwise one
with its values in `𝒜`, as `b` and `c` are then equal symbols or pairs of terms of `𝒜`. -/
theorem exists_principal_shallow_step {a b c d : Term Symbol} (ha : Shallow h a)
    (hb : Shallow h b) (hc : Shallow h c) (hd : Shallow h d)
    (hap : ∀ x, ¬ Term.Absent x (.pair a b) → Term.Absent x c ∧ Term.Absent x d)
    (hab : ∀ x, b = .var x → Closes a b) (hcd : ∀ y, c = .var y → Closes c d)
    (hs : ∃ ρ : Nat → Term Symbol, b.subst ρ = c.subst ρ) :
    ∃ σ, Principal [(b, c)] σ ∧ Shallow h (a.subst σ) ∧ Shallow h (d.subst σ) := by
  have keep : ∀ {x : Nat} {r t : Term Symbol}, Term.Absent x t →
      t.subst (compose (Term.single x r) Term.var) = t := by
    intro x r t hx
    refine (Term.subst_congr_of_absent fun v hv => ?_).trans (Term.subst_id t)
    have hvx : v ≠ x := fun e => hv (by rw [e]; exact hx)
    show (Term.single x r v).subst Term.var = Term.var v
    rw [Term.single_other x v r hvx]
    rfl
  have bind : ∀ {x : Nat} {r t : Term Symbol}, Shallow h r → Shallow h t →
      (t = .var x ∨ Term.Absent x t) →
        Shallow h (t.subst (compose (Term.single x r) Term.var)) := by
    rintro x r t hr ht (rfl | hx)
    · show Shallow h ((Term.single x r x).subst Term.var)
      rwa [Term.single_self, Term.subst_id]
    · rwa [keep hx]
  have elim : ∀ {x : Nat} {r : Term Symbol}, Term.Absent x r →
      Principal [(.var x, r)] (compose (Term.single x r) Term.var) := fun hx =>
    principal_eliminate _ _ [] Term.var hx principal_empty
  by_cases hbv : ∃ x, b = .var x
  · obtain ⟨x, rfl⟩ := hbv
    have hx := hap x fun he => he.2 rfl
    exact ⟨_, elim hx.1, bind hc ha (eq_var_or_absent_of_closes (hab x rfl)),
      bind hc hd (Or.inr hx.2)⟩
  by_cases hcv : ∃ y, c = .var y
  · obtain ⟨y, rfl⟩ := hcv
    have hy : Term.Absent y (.pair a b) :=
      Classical.byContradiction fun hn => (hap y hn).1 rfl
    obtain ⟨τ, hτ⟩ := hcd y rfl
    exact ⟨_, principal_flip b y [] _ (elim hy.2), bind hb ha (Or.inr hy.1),
      bind hb hd (eq_var_or_absent_of_closes ⟨τ, hτ.symm⟩)⟩
  obtain ⟨ρ, hρ⟩ := hs
  rcases hb.shape with ⟨x, rfl⟩ | ⟨s, rfl⟩ | ⟨b₁, b₂, rfl, hb₁, hb₂⟩
  · exact (hbv ⟨_, rfl⟩).elim
  · rcases hc.shape with ⟨y, rfl⟩ | ⟨s', rfl⟩ | ⟨c₁, c₂, rfl, -, -⟩
    · exact (hcv ⟨_, rfl⟩).elim
    · cases hρ
      exact ⟨Term.var, principal_reflexive _ [] _ principal_empty, by rwa [Term.subst_id],
        by rwa [Term.subst_id]⟩
    · cases hρ
  rcases hc.shape with ⟨y, rfl⟩ | ⟨s', rfl⟩ | ⟨c₁, c₂, rfl, hc₁, hc₂⟩
  · exact (hcv ⟨_, rfl⟩).elim
  · cases hρ
  · obtain ⟨h₁, h₂⟩ := Term.pair.inj hρ
    have hpair : ∀ e ∈ [(b₁, c₁), (b₂, c₂)], ShallowSide h e.1 ∧ ShallowSide h e.2 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hb₁, hc₁⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hb₂, hc₂⟩
      · exact nomatch he
    obtain ⟨μ, hμ, hμv⟩ := exists_principal_shallowSide hpair
      ⟨ρ, (solves_cons_iff _ _ _ ρ).mpr ⟨h₁, (solves_cons_iff _ _ _ ρ).mpr
        ⟨h₂, fun _ he => nomatch he⟩⟩⟩
    exact ⟨μ, principal_pair _ _ _ _ [] μ hμ, ha.subst fun x _ => hμv x,
      hd.subst fun x _ => hμv x⟩

/-- **The product of two flows with shallow arguments has shallow arguments** (Appendix A.6, the
proof of row 13, "Flows of routes"): if `[a, b]` and `[c, d]` have shallow arguments, `[a, b]`
closes when `b` is a variable and `[c, d]` closes when `c` is one, every flow of the path
`[a, b], [c, d]` has shallow arguments. The two flows are renamed apart (`apartFrom`), and the
product is taken with the unifier of `exists_principal_shallow_step`. -/
theorem shallow_of_flowOf_pathOf {a b c d e f : Term Symbol} (ha : Shallow h a)
    (hb : Shallow h b) (hc : Shallow h c) (hd : Shallow h d)
    (hab : ∀ x, b = .var x → Closes a b) (hcd : ∀ y, c = .var y → Closes c d)
    (hf : FlowOf (pathOf (a, b) [(c, d)]) e f) : Shallow h e ∧ Shallow h f := by
  have hren := realizes_of_renamed (renamed_apartFrom (pathOf (a, b) [(c, d)]) 0)
  have hfresh := freshScopes_apartFrom (pathOf (a, b) [(c, d)]) 0
  obtain ⟨μ, hμ⟩ := principal_of_realizes hfresh ((hren e f).mp (realizes_of_flowOf hf))
  have ren : ∀ (j : Nat) {t : Term Symbol}, Shallow h t → Shallow h (renameAt j t) :=
    fun j t ht => ht.subst fun x _ => Or.inl ⟨_, rfl⟩
  have var_of : ∀ {j x : Nat} {t : Term Symbol}, renameAt j t = .var x → ∃ v, t = .var v :=
    fun hx => exists_var_of_instance_var ⟨_, hx⟩
  obtain ⟨σ, hσ, hae, hdf⟩ := exists_principal_shallow_step (ren 0 ha) (ren 0 hb) (ren 1 hc)
    (ren 1 hd) hfresh.1
    (fun x hx => by
      obtain ⟨v, rfl⟩ := var_of hx
      exact closes_of_variant (variant_renameAt 0 a _) (hab v rfl))
    (fun y hy => by
      obtain ⟨v, rfl⟩ := var_of hy
      exact closes_of_variant (variant_renameAt 1 _ d) (hcd v rfl))
    ⟨μ, hμ.1 _ List.mem_cons_self⟩
  have hv := variant_of_flowOf hf (flowOf_product hfresh (fun x y => (hren x y).symm) hσ)
  exact ⟨hae.of_variant (variant_left hv), hdf.of_variant (variant_right hv)⟩

section OneSymbol

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **Under (H), an index whose left argument is a variable has a flow that closes** (the second
case of "Flows of routes" in the proof of row 13): its right argument is then a partner of its
left one, so the index alone is a closed route, whose flow closes under (H). -/
theorem OneSymbol.closes_of_left_var (hP : OneSymbol P R b E negAt posAt) (hH : SatisfiesH P R)
    {k : ι} (hk : HasPosition P R k) {y : Nat} (hy : (E k).1 = .var y) :
    Closes (E k).1 (E k).2 := by
  have hc : IsClosedRoute E k [] := ⟨trivial, (E k).2, Instance.refl _, instance_of_eq_var hy⟩
  have hf : FlowOf (pathOfWord E k []) (E k).1 (E k).2 := fun s t =>
    (realizes_one_iff _ _ s t).symm
  exact (closes_iff_of_flowOf hf).mpr ((flowCloses_iff _).mp
    ((hP.satisfiesH_iff_routes.mp hH).2 k [] hk (fun _ h' => nomatch h') hc))

/-- **Under (H), a word whose flow has a variable on the right has a flow that closes** (the
first case of "Flows of routes" in the proof of row 13): the right argument of its last index, of
which that variable is an instance, is a variable too, so a partner of the left argument of its
first index; the word is then a closed route, whose flow closes under (H). -/
theorem OneSymbol.closes_of_right_var (hP : OneSymbol P R b E negAt posAt)
    (hH : SatisfiesH P R) {j : ι} {js : List ι} (hj : HasPosition P R j)
    (hjs : ∀ j' ∈ js, HasPosition P R j') {u : Term Symbol} {x : Nat}
    (hf : FlowOf (pathOfWord E j js) u (.var x)) : Closes u (.var x) := by
  have hl := instance_last (realizes_of_flowOf hf)
  rw [last_pathOfWord] at hl
  obtain ⟨v, hv⟩ := exists_var_of_instance_var hl
  have hc : IsClosedRoute E j js := ⟨isRoute_of_realizes E j js _ _ (realizes_of_flowOf hf),
    (E j).1, instance_of_eq_var hv, Instance.refl _⟩
  exact (closes_iff_of_flowOf hf).mpr ((flowCloses_iff _).mp
    ((hP.satisfiesH_iff_routes.mp hH).2 j js hj hjs hc))

/-- **Under (H), the flows of the words have shallow arguments** (Appendix A.6, the proof of
row 13, "Flows of routes"): when the flows `E_j` of the indices with a position on `R` have
shallow arguments, every flow of every word of such indices has shallow arguments. By induction on
the word, its last index added by `shallow_of_flowOf_pathOf`. -/
theorem OneSymbol.shallow_of_flowOf (hP : OneSymbol P R b E negAt posAt) (hH : SatisfiesH P R)
    (hE : ∀ j, HasPosition P R j → Shallow h (E j).1 ∧ Shallow h (E j).2) {j : ι}
    (hj : HasPosition P R j) (js : List ι) :
    (∀ j' ∈ js, HasPosition P R j') → ∀ u u', FlowOf (pathOfWord E j js) u u' →
      Shallow h u ∧ Shallow h u' := by
  induction js using List.reverseRecOn with
  | nil =>
    intro _ u u' hf
    have hjf : FlowOf (pathOfWord E j []) (E j).1 (E j).2 := fun s t =>
      (realizes_one_iff _ _ s t).symm
    have hv := variant_of_flowOf hf hjf
    exact ⟨(hE j hj).1.of_variant (variant_left hv), (hE j hj).2.of_variant (variant_right hv)⟩
  | append_singleton js k ih =>
    intro hjs e f hf
    have hk := hjs k (List.mem_append_right _ (List.mem_singleton_self k))
    have hjs' : ∀ j' ∈ js, HasPosition P R j' := fun j' h' => hjs j' (List.mem_append_left _ h')
    have hr := realizes_of_flowOf hf
    rw [pathOfWord_append E j js k [], realizes_appendPath] at hr
    obtain ⟨z, hz, -⟩ := hr
    obtain ⟨a, a', hab⟩ := exists_flowOf_of_realizes hz
    obtain ⟨ha, ha'⟩ := ih hjs' a a' hab
    have hkf : FlowOf (pathOfWord E k []) (E k).1 (E k).2 := fun s t =>
      (realizes_one_iff _ _ s t).symm
    rw [pathOfWord_append E j js k [], flowOf_appendPath_iff hab hkf] at hf
    exact shallow_of_flowOf_pathOf ha ha' (hE k hk).1 (hE k hk).2
      (fun x hx => by
        subst hx
        exact hP.closes_of_right_var hH hj hjs' hab)
      (fun _ hy => hP.closes_of_left_var hH hk hy) hf

/-- **Row 13's bound** (Theorem 7.12, RES-082, row 13 of its Table 5): a finite one-symbol
programme whose arguments on `R` are shallow satisfies (H) on `R` exactly when it satisfies
`H_h`, for `h := hgt(P)`. Under (H) the flows of its words have shallow arguments, of height at
most `h`, and by Theorem 7.26(2) (RES-139) that bounds the heights of the matchings, as row 13
lies in row 15 (`OneSymbol.shiftGraded_satisfiesHeight_iff_words`). -/
theorem OneSymbol.shallow_satisfiesH_iff_hgt [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hs : ShallowArguments P R) : SatisfiesH P R ↔ SatisfiesHeight P R (hgt P R) := by
  refine ⟨fun hH => ?_, SatisfiesHeight.satisfiesH⟩
  have hE : ∀ j, HasPosition P R j → Shallow (hgt P R) (E j).1 ∧ Shallow (hgt P R) (E j).2 :=
    fun j hj =>
      ⟨(hs j _ (mem_of_literalAt (hP.neg j hj)) hP.mem).shallow
          (Matchings.height_le_hgt j _ (mem_of_literalAt (hP.neg j hj)) hP.mem),
        (hs j _ (mem_of_literalAt (hP.pos j hj)) hP.mem).shallow
          (Matchings.height_le_hgt j _ (mem_of_literalAt (hP.pos j hj)) hP.mem)⟩
  refine (hP.shiftGraded_satisfiesHeight_iff_words
    (hP.shiftGradedOn_of_shallowArguments hs) hH).mpr fun j js hj hjs u u' hf => ?_
  obtain ⟨hu, hu'⟩ := hP.shallow_of_flowOf hH hE hj js hjs u u' hf
  exact ⟨hu.height_le, hu'.height_le⟩

end OneSymbol

/-- **Row 13's bound, on its class** (Theorem 7.12, RES-082, row 13 of its Table 5): a finite
programme of row 13 satisfies (H) on `R` exactly when it satisfies `H_h`, for `h := hgt(P)`; with
no position on `R`, both hold. The symbol `c` plays the paper's `nil`. -/
theorem ShallowProgramme.satisfiesH_iff_hgt [Fintype ι] {P : ι → Clause Symbol}
    {R : Symbol → Prop} (c : Symbol) (hp : ShallowProgramme P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (hgt P R) := by
  rcases hp with ⟨⟨b, E, negAt, posAt, hP⟩ | hno, hs⟩
  · exact hP.shallow_satisfiesH_iff_hgt hs
  · exact ⟨fun _ => satisfiesHeight_of_forall_not_hasPosition hno c _,
      SatisfiesHeight.satisfiesH⟩

/-! ## Row 13 from the clauses -/

/-- Whether a term is a shallow argument. -/
def isShallowArgument : Term Symbol → Bool
  | .var _ => true
  | .symbol _ => true
  | .pair a b => isVariableOrGround (.pair a b) || (isVariableOrGround a && isVariableOrGround b)

/-- `isShallowArgument` passes exactly on the shallow arguments. -/
theorem isShallowArgument_iff {t : Term Symbol} :
    isShallowArgument t = true ↔ ShallowArgument t := by
  cases t with
  | var x => exact ⟨fun _ => Or.inl (Or.inl ⟨x, rfl⟩), fun _ => rfl⟩
  | symbol _ => exact ⟨fun _ => Or.inl (Or.inr fun _ => trivial), fun _ => rfl⟩
  | pair a b =>
    change (isVariableOrGround (.pair a b) || (isVariableOrGround a && isVariableOrGround b)) =
      true ↔ _
    rw [Bool.or_eq_true, Bool.and_eq_true, isVariableOrGround_iff, isVariableOrGround_iff,
      isVariableOrGround_iff]
    constructor
    · rintro (hg | ⟨h₁, h₂⟩)
      · exact Or.inl hg
      · exact Or.inr ⟨a, b, rfl, h₁, h₂⟩
    · rintro (hg | ⟨t₁, t₂, he, h₁, h₂⟩)
      · exact Or.inl hg
      · cases he
        exact Or.inr ⟨h₁, h₂⟩

section Clauses

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι)

/-- **Whether the arguments of `P` on `R` are shallow**, read from the clauses of the indices in
`idx`. -/
def shallowArgumentsB : Bool :=
  idx.all fun j => (argumentsOnR P R j).all isShallowArgument

variable {P R idx}

/-- **The check of the arguments of row 13 is correct**: when `idx` lists every index,
`shallowArgumentsB` passes exactly when every argument of `P` on `R` is shallow. -/
theorem shallowArgumentsB_iff (hidx : ∀ j, j ∈ idx) :
    shallowArgumentsB P R idx = true ↔ ShallowArguments P R := by
  simp only [shallowArgumentsB, List.all_eq_true]
  constructor
  · intro h i a ha hR
    exact isShallowArgument_iff.mp (h i (hidx i) a.arg (mem_argumentsOnR.mpr ⟨a, ha, hR, rfl⟩))
  · intro h j _ t ht
    obtain ⟨a, ha, hR, rfl⟩ := mem_argumentsOnR.mp ht
    exact isShallowArgument_iff.mpr (h j a ha hR)

end Clauses

/-! ## The decision -/

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι]

/-- **The decision of (H) in row 13**: `none` when some argument of `P` on `R` is not shallow, and
otherwise the decision of row 15 (`hDecision`), which applies exactly when `P` lies in row 13, as
row 13 lies in row 15. The answers mean this only when `idx` lists every index;
`shallowDecisionOn` takes the list with the proof that it lists every index. -/
def shallowDecision (idx : List ι) : Option Bool :=
  if shallowArgumentsB P R idx then hDecision P R idx else none

variable {P R}

/-- **`shallowDecision` says when it does not apply**: it returns `none` exactly when `P` does not
lie in row 13. -/
theorem shallowDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    shallowDecision P R idx = none ↔ ¬ ShallowProgramme P R := by
  unfold shallowDecision
  split
  · rename_i h
    have hs := (shallowArgumentsB_iff hidx).mp h
    rw [hDecision_eq_none_iff hidx, hs.isShiftGradedOneSymbol_iff]
    exact ⟨fun h' hp => h' hp.1, fun h' hp => h' ⟨hp, hs⟩⟩
  · rename_i h
    exact ⟨fun _ hp => h ((shallowArgumentsB_iff hidx).mpr hp.2), fun _ => rfl⟩

/-- **`shallowDecision` decides (H) in row 13** (Theorem 7.12, RES-082, row 13 of its Table 5, the
decision of (H) and of whether `P` lies in the row): it returns `some v` exactly when `P` lies in
row 13 and `v` says whether `P` satisfies (H) on `R`. -/
theorem shallowDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    shallowDecision P R idx = some v ↔ ShallowProgramme P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold shallowDecision
  split
  · rename_i h
    have hs := (shallowArgumentsB_iff hidx).mp h
    rw [hDecision_eq_some_iff hidx v, hs.isShiftGradedOneSymbol_iff]
    exact ⟨fun ⟨hc, hv⟩ => ⟨⟨hc, hs⟩, hv⟩, fun ⟨⟨hc, _⟩, hv⟩ => ⟨hc, hv⟩⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'),
      fun ⟨hp, _⟩ => absurd ((shallowArgumentsB_iff hidx).mpr hp.2) h⟩

variable (P R)

/-- **The decision of (H) in row 13 on a list of every index**: `shallowDecision` on the list of
`idx`, whose answers need no further hypothesis (`shallowDecisionOn_eq_none_iff`,
`shallowDecisionOn_eq_some_iff`). -/
def shallowDecisionOn (idx : IndexList ι) : Option Bool :=
  shallowDecision P R idx.list

variable {P R}

/-- **`shallowDecisionOn` says when it does not apply**: it returns `none` exactly when `P` does
not lie in row 13. -/
theorem shallowDecisionOn_eq_none_iff (idx : IndexList ι) :
    shallowDecisionOn P R idx = none ↔ ¬ ShallowProgramme P R :=
  shallowDecision_eq_none_iff idx.mem_list

/-- **`shallowDecisionOn` decides (H) in row 13** (Theorem 7.12, RES-082, row 13 of its Table 5):
it returns `some v` exactly when `P` lies in row 13 and `v` says whether `P` satisfies (H) on
`R`. -/
theorem shallowDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    shallowDecisionOn P R idx = some v ↔ ShallowProgramme P R ∧ (v = true ↔ SatisfiesH P R) :=
  shallowDecision_eq_some_iff idx.mem_list v

end Decision

end Matchings
end Contraction
