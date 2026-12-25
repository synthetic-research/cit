import TranscendentalSyntaxMathlib.Unification.CutHeights
import TranscendentalSyntaxMathlib.Width.ShallowArguments

/-!
# Row 3: flat partners

Row 3 ("flat partners") of Table 5 of Theorem 7.12 (RES-082) of Paper IV (Resources), Section 7.7:
for each pair of partners on `R`, decomposing the equation of their arguments, renamed apart, at
the pairs on both sides, and dropping the equations between equal ground terms, leaves only
equations between two variables, or between a variable and a ground term. Its bound is `2h`, for
`h := hgt(P)`.

* **Decomposition** (`decompose`, `solves_decompose`, `solves_flatMap_decompose`,
  `decompose_rename`, `height_le_of_mem_decompose`): the equations that `s ≐ t` leaves when it is
  decomposed at the pairs of both sides. They have the unifiers of `s ≐ t`, renaming the two sides
  renames them, and their sides are subterms of `s` and `t`.
* **The row** (`FlatEquation`, `FlatResidual`, `FlatPartners`): the equations that row 3 allows
  after decomposition, and the row. Renaming changes the kind of no equation
  (`flatResidual_rename_iff`), so the row is read on the arguments as they are
  (`flatPartners_iff`).
* **Its bound** (`FlatPartners.ground_unifier_of_solvable`, `FlatPartners.satisfiesH_iff`,
  `FlatPartners.satisfiesH_iff_hgt`): a solvable matching has a ground unifier whose values have
  height at most `h`, under which every argument on `R` of every instance, linked or not, has
  height at most `2h`; so a finite programme of row 3 satisfies (H) on `R` exactly when it
  satisfies `H_{2h}`.
* **Tree matchings** (`FlatPartners.satisfiesH_iff_treeMatchings`): it satisfies (H) exactly when
  every tree matching is solvable.
* **The decision** (`flatPartnersB`, `flatPartnersB_iff`, `decideFlatPartners`, `flatDecision`,
  `flatDecision_eq_none_iff`, `flatDecision_eq_some_iff`, `decideSatisfiesHOfFlatPartners`, and
  `flatDecisionOn` on a list of every index): whether `P` lies in row 3, read from its clauses
  with the partners decided by the unifier (`linkB`), and, when it does, whether it satisfies (H),
  by the check of `H_{2h}` (`summaryCheck`, Proposition 7.5(2)).

The bound follows the printed proof (Appendix A.6, "Rows 1, 3 and 13"). The equations that the
links of a matching leave after decomposition have as sides variables and ground terms of height
at most `h`, the terms of row 13's `𝒜` for the bound `h + 1` (`ShallowSide`); so the principal
unifier that the core's unifier finds binds every variable to such a term
(`exists_principal_shallowSide`), and the symbol `c`, the paper's `nil`, grounds the variables
that remain. The printed decision of (H) summarises tree matchings by the partitions that their
equations induce, in exponential time, and in polynomial time when the arguments are also linear;
here (H) is decided by the check of `H_{2h}`, and neither that procedure nor these costs are
formalised.

Uses, from the core: `Term` with `subst`, `subst_var`, `subst_pair`, `subst_comp`, `rename`,
`vars`, `Absent`; `Item`, `Item.literal?`, `Literal`, `Literal.Complementary`;
`Interaction.literal`, `Interaction.equations`, `Interaction.argument`, `Interaction.Solvable`;
`slot`; `FiniteUnification.Equation`, `Solves`, `solves_append_iff`; `ProtectedFork.height`. From this package: `Width/ShallowArguments.lean`
(`ShallowSide`, `ShallowSide.subst`, `exists_principal_shallowSide`), `Width/GroundRoutes.lean`
(`GroundWithin`), `Width/HeightDecision.lean` (`subst_of_ground`), `Unification/CutHeights.lean`
(`Unifiers.height_subst_le_add`), `Width/Rounds.lean` (`height_rename`),
`Width/GradedMatchings.lean` (`mem_equations`), `Width/GradedRounds.lean`
(`exists_mem_of_literal`), `Width/Matchings.lean` (`IsMatching`, `IsTreeMatching`,
`HeightsAtMost`, `hgt`, `height_le_hgt`, `SatisfiesH`, `SatisfiesHeight`,
`SatisfiesHeight.satisfiesH`), `Width/TreeCoverings.lean` (`satisfiesHeight_iff_treeMatchings`),
`Width/TreeSummaries.lean` (`linkB`, `linkB_iff`, `summaryCheck`, `summaryCheck_iff`),
`Width/RouteFlows.lean` (`literalAt`, `lt_length_of_literalAt`), `Width/ShiftGradedClauses.lean`
(`mem_of_literalAt`), `Width/ShiftGradedHypothesis.lean` (`IndexList`),
`Width/GradedDecision.lean` (`heightBound`, `heightsAtMost_heightBound`) and
`Width/VariablesOrGround.lean` (`isVariableOrGround`, `isVariableOrGround_iff`,
`forall_absent_iff_vars_eq_nil`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Decomposition at the pairs -/

/-- **Decomposition at the pairs of both sides** (row 3 of Table 5 of Theorem 7.12, RES-082): when
`s` and `t` are both pairs, the equations that their components leave, and otherwise `s ≐ t`
itself. -/
def decompose : Term Symbol → Term Symbol → List (Equation Symbol)
  | .pair a b, .pair c d => decompose a c ++ decompose b d
  | s, t => [(s, t)]

/-- A substitution solves one equation exactly when it unifies its two sides. -/
theorem solves_singleton {e : Equation Symbol} {ρ : Nat → Term Symbol} :
    Solves [e] ρ ↔ e.1.subst ρ = e.2.subst ρ := by
  simp [Solves]

/-- **Decomposition keeps the unifiers**: a substitution solves the equations that `s ≐ t` leaves
exactly when it unifies `s` and `t`. -/
theorem solves_decompose (ρ : Nat → Term Symbol) (s t : Term Symbol) :
    Solves (decompose s t) ρ ↔ s.subst ρ = t.subst ρ := by
  induction s generalizing t with
  | pair a b iha ihb =>
    cases t with
    | pair c d =>
      rw [decompose, solves_append_iff, iha, ihb, Term.subst_pair, Term.subst_pair,
        Term.pair.injEq]
    | var _ => exact solves_singleton
    | symbol _ => exact solves_singleton
  | var _ => exact solves_singleton
  | symbol _ => exact solves_singleton

/-- **Decomposing every equation of a system keeps its unifiers.** -/
theorem solves_flatMap_decompose (ρ : Nat → Term Symbol) (E : List (Equation Symbol)) :
    Solves (E.flatMap fun e => decompose e.1 e.2) ρ ↔ Solves E ρ := by
  constructor
  · intro h e he
    exact (solves_decompose ρ e.1 e.2).mp fun e' he' => h e' (List.mem_flatMap.mpr ⟨e, he, he'⟩)
  · intro h e' he'
    obtain ⟨e, he, he'⟩ := List.mem_flatMap.mp he'
    exact (solves_decompose ρ e.1 e.2).mpr (h e he) e' he'

/-- **Renaming the two sides renames the equations that they leave**: renamings keep pairs,
variables and symbols. -/
theorem decompose_rename (f g : Nat → Nat) (s t : Term Symbol) :
    decompose (s.rename f) (t.rename g) =
      (decompose s t).map fun e => (e.1.rename f, e.2.rename g) := by
  induction s generalizing t with
  | pair a b iha ihb =>
    cases t with
    | pair c d =>
      change decompose (.pair (a.rename f) (b.rename f)) (.pair (c.rename g) (d.rename g)) = _
      rw [decompose, decompose, iha, ihb, List.map_append]
    | var _ => rfl
    | symbol _ => rfl
  | var _ => cases t <;> rfl
  | symbol _ => cases t <;> rfl

/-- The equations that decomposition leaves join subterms of the two sides, of no greater
height. -/
theorem height_le_of_mem_decompose {e : Equation Symbol} (s t : Term Symbol)
    (he : e ∈ decompose s t) : height e.1 ≤ height s ∧ height e.2 ≤ height t := by
  induction s generalizing t with
  | pair a b iha ihb =>
    cases t with
    | pair c d =>
      have ma := Nat.le_max_left (height a) (height b)
      have mb := Nat.le_max_right (height a) (height b)
      have mc := Nat.le_max_left (height c) (height d)
      have md := Nat.le_max_right (height c) (height d)
      change height e.1 ≤ 1 + max (height a) (height b) ∧
        height e.2 ≤ 1 + max (height c) (height d)
      rcases List.mem_append.mp he with he | he
      · obtain ⟨h₁, h₂⟩ := iha c he
        omega
      · obtain ⟨h₁, h₂⟩ := ihb d he
        omega
    | var _ =>
      rw [List.mem_singleton.mp he]
      exact ⟨le_rfl, le_rfl⟩
    | symbol _ =>
      rw [List.mem_singleton.mp he]
      exact ⟨le_rfl, le_rfl⟩
  | var _ =>
    rw [List.mem_singleton.mp he]
    exact ⟨le_rfl, le_rfl⟩
  | symbol _ =>
    rw [List.mem_singleton.mp he]
    exact ⟨le_rfl, le_rfl⟩

/-! ## The row -/

/-- A **flat equation** (row 3 of Table 5 of Theorem 7.12, RES-082): an equation between two
variables, or between a variable and a ground term, in either order. -/
def FlatEquation (e : Equation Symbol) : Prop :=
  ((∃ x, e.1 = .var x) ∧ ((∃ y, e.2 = .var y) ∨ ∀ y, Term.Absent y e.2)) ∨
    ((∀ y, Term.Absent y e.1) ∧ ∃ x, e.2 = .var x)

/-- An equation that **row 3 allows after decomposition**: one between two equal ground terms,
which the paper drops, or a flat equation. -/
def FlatResidual (e : Equation Symbol) : Prop :=
  ((∀ y, Term.Absent y e.1) ∧ e.1 = e.2) ∨ FlatEquation e

/-- **Row 3 of Table 5** ("flat partners", Theorem 7.12, RES-082): for any two partners on `R`,
decomposing the equation of their arguments, renamed apart by `slot 0` and `slot 1` as in
`complementary_iff_solvable`, at the pairs of both sides leaves only equations between equal
ground terms and flat equations. -/
def FlatPartners (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∀ (i i' : ι) (a b : Literal Symbol), Item.literal a ∈ P i → Item.literal b ∈ P i' →
    R a.symbol → a.Complementary b →
      ∀ e ∈ decompose (a.arg.rename (slot 0)) (b.arg.rename (slot 1)), FlatResidual e

/-- A renamed term is a variable exactly when the term is one. -/
theorem exists_eq_var_rename (f : Nat → Nat) (t : Term Symbol) :
    (∃ x, t.rename f = .var x) ↔ ∃ x, t = .var x := by
  cases t with
  | var y => exact ⟨fun _ => ⟨y, rfl⟩, fun _ => ⟨f y, rfl⟩⟩
  | symbol _ => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
  | pair _ _ => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩

/-- A renamed term is ground exactly when the term is. -/
theorem ground_rename_iff (f : Nat → Nat) :
    ∀ t : Term Symbol, (∀ y, Term.Absent y (t.rename f)) ↔ ∀ y, Term.Absent y t
  | .var x => ⟨fun h => absurd rfl (h (f x)), fun h => absurd rfl (h x)⟩
  | .symbol _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | .pair a b => by
    have ha := ground_rename_iff f a
    have hb := ground_rename_iff f b
    change (∀ y, Term.Absent y (a.rename f) ∧ Term.Absent y (b.rename f)) ↔
      ∀ y, Term.Absent y a ∧ Term.Absent y b
    rw [forall_and, forall_and, ha, hb]

/-- **Renaming changes the kind of no equation**: renaming the two sides of an equation, each by
its own renaming, keeps it between equal ground terms or flat, and makes no other equation so. -/
theorem flatResidual_rename_iff (f g : Nat → Nat) (e : Equation Symbol) :
    FlatResidual (e.1.rename f, e.2.rename g) ↔ FlatResidual e := by
  obtain ⟨s, t⟩ := e
  unfold FlatResidual FlatEquation
  dsimp only
  rw [ground_rename_iff f s, ground_rename_iff g t, exists_eq_var_rename f s,
    exists_eq_var_rename g t]
  refine or_congr_left ⟨fun ⟨hg, he⟩ => ⟨hg, ?_⟩, fun ⟨hg, he⟩ => ⟨hg, ?_⟩⟩
  · have hs : s.rename f = s := subst_of_ground hg _
    have hgt : ∀ y, Term.Absent y (t.rename g) := by
      rw [← he, hs]
      exact hg
    have ht : t.rename g = t := subst_of_ground ((ground_rename_iff g t).mp hgt) _
    exact hs.symm.trans (he.trans ht)
  · subst he
    exact (subst_of_ground hg _).trans (subst_of_ground hg _).symm

/-- **The row read on the arguments as they are**: renaming the two sides apart renames the
equations that decomposition leaves (`decompose_rename`), and changes the kind of none of them
(`flatResidual_rename_iff`). -/
theorem forall_flatResidual_decompose_rename (f g : Nat → Nat) (s t : Term Symbol) :
    (∀ e ∈ decompose (s.rename f) (t.rename g), FlatResidual e) ↔
      ∀ e ∈ decompose s t, FlatResidual e := by
  rw [decompose_rename]
  simp only [List.forall_mem_map, flatResidual_rename_iff]

/-- **Row 3 on the arguments as they are**: `P` has flat partners on `R` exactly when, for any two
partners on `R`, decomposing the equation of their arguments as they are leaves only equations
between equal ground terms and flat equations. -/
theorem flatPartners_iff {P : ι → Clause Symbol} {R : Symbol → Prop} :
    FlatPartners P R ↔ ∀ (i i' : ι) (a b : Literal Symbol), Item.literal a ∈ P i →
      Item.literal b ∈ P i' → R a.symbol → a.Complementary b →
        ∀ e ∈ decompose a.arg b.arg, FlatResidual e := by
  simp only [FlatPartners, forall_flatResidual_decompose_rename]

/-- The sides of an equation that row 3 allows are variables or ground terms. -/
theorem FlatResidual.sides {e : Equation Symbol} (he : FlatResidual e) :
    ((∃ x, e.1 = .var x) ∨ ∀ y, Term.Absent y e.1) ∧
      ((∃ x, e.2 = .var x) ∨ ∀ y, Term.Absent y e.2) := by
  rcases he with ⟨hg, he⟩ | ⟨hx, h₂⟩ | ⟨hg, hx⟩
  · refine ⟨Or.inr hg, Or.inr ?_⟩
    rw [← he]
    exact hg
  · exact ⟨Or.inl hx, h₂⟩
  · exact ⟨Or.inr hg, Or.inl hx⟩

/-- A variable, or a ground term of height at most `H`, lies in `𝒜` for the bound `H + 1`. -/
theorem shallowSide_succ_of {s : Term Symbol} {H : Nat}
    (hs : (∃ x, s = .var x) ∨ ∀ y, Term.Absent y s) (hh : height s ≤ H) :
    ShallowSide (H + 1) s :=
  hs.imp id fun hg => ⟨hg, Nat.lt_succ_of_le hh⟩

/-- Renaming keeps a term in `𝒜`. -/
theorem ShallowSide.rename {h : Nat} {s : Term Symbol} (hs : ShallowSide h s) (f : Nat → Nat) :
    ShallowSide h (s.rename f) :=
  hs.subst fun x _ => Or.inl ⟨f x, rfl⟩

/-! ## The bound -/

section Bound

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **The decomposed equations of a matching of row 3 lie in `𝒜`** (the proof of row 3 of Table 5
of Theorem 7.12, RES-082): when the arguments on `R` have height at most `H`, decomposing the
equation of each link at the pairs of both sides leaves equations whose sides are variables or
ground terms of height at most `H`, the terms of `𝒜` for the bound `H + 1`. For a link between
two occurrences of one instance, the two sides share their renaming, and this changes
nothing. -/
theorem FlatPartners.shallowSide_of_mem_decompose (hP : FlatPartners P R) {H : Nat}
    (hH : HeightsAtMost P R H) {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ)
    {e : Equation Symbol} (he : e ∈ (Γ.equations P).flatMap fun e => decompose e.1 e.2) :
    ShallowSide (H + 1) e.1 ∧ ShallowSide (H + 1) e.2 := by
  obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, h₁, h₂⟩ := mem_equations he₀
  obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners l hl
  simp only [Interaction.argument, ha, hb, Option.map_some, Option.some.injEq] at h₁ h₂
  obtain ⟨i, -, hai⟩ := exists_mem_of_literal ha
  obtain ⟨i', -, hbi⟩ := exists_mem_of_literal hb
  rw [← h₁, ← h₂, decompose_rename] at he
  obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
  obtain ⟨hs₁, hs₂⟩ := (flatPartners_iff.mp hP i i' a b hai hbi hR hc e₁ he₁).sides
  obtain ⟨hh₁, hh₂⟩ := height_le_of_mem_decompose _ _ he₁
  exact ⟨(shallowSide_succ_of hs₁ (hh₁.trans (hH i a hai hR))).rename _,
    (shallowSide_succ_of hs₂ (hh₂.trans (hH i' b hbi (hc.2.1 ▸ hR)))).rename _⟩

/-- **A solvable matching of row 3 has a short ground unifier** (row 3 of Table 5 of
Theorem 7.12, RES-082, Paper IV Appendix A.6, "Rows 1, 3 and 13"): if the arguments on `R` have
height at most `H`, a solvable matching has a ground unifier whose values have height at most
`H`, under which every argument on `R` of every instance, linked or not, has height at most
`H + H`. The symbol `c` plays the paper's `nil`. -/
theorem FlatPartners.ground_unifier_of_solvable (c : Symbol) (hP : FlatPartners P R) {H : Nat}
    (hH : HeightsAtMost P R H) {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ)
    (hs : Γ.Solvable P) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ H + H := by
  obtain ⟨ρ, hρ⟩ := hs
  obtain ⟨μ, hμ, hv⟩ := exists_principal_shallowSide
    (fun e he => hP.shallowSide_of_mem_decompose hH hΓ he)
    ⟨ρ, (solves_flatMap_decompose ρ _).mpr hρ⟩
  let σ : Nat → Term Symbol := fun x => (μ x).subst fun _ => .symbol c
  have hσ : ∀ x, GroundWithin H (σ x) := by
    intro x
    rcases hv x with ⟨y, hy⟩ | ⟨hg, hh⟩
    · have hx : σ x = .symbol c := by simp only [σ, hy, Term.subst_var]
      rw [hx]
      exact ⟨fun _ => trivial, Nat.zero_le _⟩
    · have hx : σ x = μ x := subst_of_ground hg _
      rw [hx]
      exact ⟨hg, Nat.le_of_lt_succ hh⟩
  refine ⟨σ, ?_, fun x => (hσ x).1, ?_⟩
  · intro e he
    have h := (solves_flatMap_decompose μ _).mp hμ.1 e he
    show e.1.subst (fun x => (μ x).subst fun _ => .symbol c) =
      e.2.subst (fun x => (μ x).subst fun _ => .symbol c)
    rw [← Term.subst_comp, ← Term.subst_comp, h]
  · intro o a ha hR
    obtain ⟨i, -, hai⟩ := exists_mem_of_literal ha
    have h₁ := Unifiers.height_subst_le_add (fun x => (hσ x).2) (a.arg.rename (slot o.inst))
    rw [height_rename] at h₁
    exact h₁.trans (Nat.add_le_add_right (hH i a hai hR) H)

/-- **(H) implies `H_{H+H}` in row 3**, when the arguments on `R` have height at most `H` (row 3
of Table 5 of Theorem 7.12, RES-082, with Definition 7.2, RES-072). -/
theorem FlatPartners.satisfiesHeight (c : Symbol) (hP : FlatPartners P R) {H : Nat}
    (hH : HeightsAtMost P R H) (h : SatisfiesH P R) : SatisfiesHeight P R (H + H) :=
  fun _ hΓ => hP.ground_unifier_of_solvable c hH hΓ (h _ hΓ)

/-- **(H) is `H_{H+H}` in row 3**, when the arguments on `R` have height at most `H` (row 3 of
Table 5 of Theorem 7.12, RES-082, with Definition 7.2, RES-072). -/
theorem FlatPartners.satisfiesH_iff (c : Symbol) (hP : FlatPartners P R) {H : Nat}
    (hH : HeightsAtMost P R H) : SatisfiesH P R ↔ SatisfiesHeight P R (H + H) :=
  ⟨hP.satisfiesHeight c hH, SatisfiesHeight.satisfiesH⟩

/-- **Row 3's bound** (Theorem 7.12, RES-082, row 3 of its Table 5, with Definition 7.2, RES-072):
a finite programme of row 3 satisfies (H) on `R` exactly when it satisfies `H_{2h}`, for
`h := hgt(P)`. The symbol `c` plays the paper's `nil`. -/
theorem FlatPartners.satisfiesH_iff_hgt [Fintype ι] (c : Symbol) (hP : FlatPartners P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (2 * hgt P R) := by
  rw [Nat.two_mul]
  exact hP.satisfiesH_iff c height_le_hgt

/-- **(H) in row 3 is read on its tree matchings** (the proof of row 3 of Table 5 of
Theorem 7.12, RES-082): a finite programme of row 3 satisfies (H) on `R` exactly when every tree
matching of it is solvable. The printed proof finds, in a matching that is not solvable, a clash
and then, by Proposition 7.4, a tree matching that is not solvable; here a solvable matching has
a ground unifier within height `2h` (`FlatPartners.ground_unifier_of_solvable`), so the tree
matchings give `H_{2h}` by Proposition 7.5(1) (`satisfiesHeight_iff_treeMatchings`). -/
theorem FlatPartners.satisfiesH_iff_treeMatchings [Fintype ι] (c : Symbol)
    (hP : FlatPartners P R) :
    SatisfiesH P R ↔
      ∀ Γ : TranscendentalSyntax.Interaction ι, IsTreeMatching P R Γ → Γ.Solvable P := by
  have : Nonempty Symbol := ⟨c⟩
  refine ⟨fun h Γ hΓ => h Γ hΓ.1, fun h => ?_⟩
  rw [hP.satisfiesH_iff c height_le_hgt, satisfiesHeight_iff_treeMatchings]
  exact fun Γ hΓ => hP.ground_unifier_of_solvable c height_le_hgt hΓ.1 (h Γ hΓ)

end Bound

/-! ## Row 3 from the clauses -/

/-- Whether a term is a variable. -/
def isVariable : Term Symbol → Bool
  | .var _ => true
  | _ => false

/-- `isVariable` passes exactly on the variables. -/
theorem isVariable_iff {t : Term Symbol} : isVariable t = true ↔ ∃ x, t = .var x := by
  cases t with
  | var x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  | symbol _ => exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
  | pair _ _ => exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩

/-- A term is ground exactly when the list of its variables is empty. -/
theorem vars_isEmpty_iff {t : Term Symbol} : t.vars.isEmpty = true ↔ ∀ y, Term.Absent y t := by
  rw [List.isEmpty_iff, forall_absent_iff_vars_eq_nil]

/-- The literal of a clause at a position of it. -/
theorem literalAt_of_getElem? {P : ι → Clause Symbol} {i : ι} {r : Nat} {a : Literal Symbol}
    (h : (P i)[r]? = some (.literal a)) : literalAt P i r = some a := by
  show ((P i)[r]?).bind Item.literal? = some a
  rw [h]
  rfl

section Clauses

variable [DecidableEq Symbol]

/-- Whether an equation is one that row 3 allows after decomposition. -/
def flatResidualB (e : Equation Symbol) : Bool :=
  (e.1.vars.isEmpty && decide (e.1 = e.2)) || (isVariable e.1 && isVariableOrGround e.2) ||
    (e.1.vars.isEmpty && isVariable e.2)

/-- `flatResidualB` passes exactly on the equations that row 3 allows after decomposition. -/
theorem flatResidualB_iff {e : Equation Symbol} : flatResidualB e = true ↔ FlatResidual e := by
  simp only [flatResidualB, FlatResidual, FlatEquation, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, isVariable_iff, isVariableOrGround_iff, vars_isEmpty_iff, or_assoc]

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- Whether the literals at the position `r` of `j` and the position `r'` of `j'` leave, after
decomposition, only equations that row 3 allows; `true` when one of the positions holds no
literal. -/
def flatAt (j : ι) (r : Nat) (j' : ι) (r' : Nat) : Bool :=
  match literalAt P j r, literalAt P j' r' with
  | some a, some b => (decompose a.arg b.arg).all flatResidualB
  | _, _ => true

/-- **Whether `P` has flat partners**, read from the clauses of the indices in `idx`: any two
positions that hold partners on `R`, as the unifier decides them (`linkB`), leave only equations
that row 3 allows. -/
def flatPartnersB (idx : List ι) : Bool :=
  idx.all fun j => idx.all fun j' => (List.range (P j).length).all fun r =>
    (List.range (P j').length).all fun r' => !linkB P R j r j' r' || flatAt P j r j' r'

variable {P R}

/-- **The check of row 3 is correct**: when `idx` lists every index, `flatPartnersB` passes
exactly when `P` has flat partners on `R` (row 3 of Table 5 of Theorem 7.12, RES-082). -/
theorem flatPartnersB_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    flatPartnersB P R idx = true ↔ FlatPartners P R := by
  rw [flatPartners_iff]
  simp only [flatPartnersB, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h i i' a b ha hb hR hc e he
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨r', hr'⟩ := List.mem_iff_getElem?.mp hb
    have hla := literalAt_of_getElem? hr
    have hlb := literalAt_of_getElem? hr'
    have hl : linkB P R i r i' r' = true := linkB_iff.mpr ⟨a, b, hla, hlb, hR, hc⟩
    have hf := (h i (hidx i) i' (hidx i') r (lt_length_of_literalAt hla) r'
      (lt_length_of_literalAt hlb)).resolve_left (by rw [hl]; decide)
    simp only [flatAt, hla, hlb, List.all_eq_true] at hf
    exact flatResidualB_iff.mp (hf e he)
  · intro h j _ j' _ r _ r' _
    by_cases hl : linkB P R j r j' r' = true
    · obtain ⟨a, b, ha, hb, hR, hc⟩ := linkB_iff.mp hl
      refine Or.inr ?_
      simp only [flatAt, ha, hb, List.all_eq_true]
      exact fun e he => flatResidualB_iff.mpr
        (h j j' a b (mem_of_literalAt ha) (mem_of_literalAt hb) hR hc e he)
    · exact Or.inl (by simpa using hl)

/-- **Whether `P` lies in row 3 is decidable**, for a programme with finitely many indices, listed
in `idx`: by `flatPartnersB`, through `decidable_of_iff`. -/
def decideFlatPartners {idx : List ι} (hidx : ∀ j, j ∈ idx) : Decidable (FlatPartners P R) :=
  decidable_of_iff _ (flatPartnersB_iff hidx)

end Clauses

/-! ## The decision -/

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

/-- **The decision of (H) in row 3**: `none` when `P` does not have flat partners, and otherwise
the answer of the check of `H_{2h}` (`summaryCheck`), for the computed bound `h` of the heights.
The symbol `z` plays the paper's `nil`. The answers mean this only when `idx` lists every index,
as `flatDecision_eq_none_iff` and `flatDecision_eq_some_iff` assume; `flatDecisionOn` takes the
list with the proof that it lists every index. -/
def flatDecision (idx : List ι) : Option Bool :=
  if flatPartnersB P R idx then some (summaryCheck P R z idx (2 * heightBound P R idx)) else none

variable {P R}

/-- **`flatDecision` says when it does not apply**: it returns `none` exactly when `P` does not
have flat partners on `R`. -/
theorem flatDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    flatDecision P R z idx = none ↔ ¬ FlatPartners P R := by
  rw [← flatPartnersB_iff hidx]
  unfold flatDecision
  split <;> simp_all

/-- **`flatDecision` decides (H) in row 3** (Theorem 7.12, RES-082, row 3 of its Table 5, the
decision of (H) and of whether `P` lies in the row): it returns `some v` exactly when `P` has
flat partners on `R` and `v` says whether `P` satisfies (H) on `R`. -/
theorem flatDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    flatDecision P R z idx = some v ↔ FlatPartners P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold flatDecision
  split
  · rename_i h
    have hf := (flatPartnersB_iff hidx).mp h
    have hc : summaryCheck P R z idx (2 * heightBound P R idx) = true ↔ SatisfiesH P R := by
      rw [Nat.two_mul]
      exact (summaryCheck_iff P R z hidx _).trans
        (hf.satisfiesH_iff z (heightsAtMost_heightBound hidx)).symm
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨hf, hc⟩
    · rintro ⟨-, hv⟩
      cases v <;> cases e : summaryCheck P R z idx (2 * heightBound P R idx) <;> simp_all
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    intro hf
    exact absurd ((flatPartnersB_iff hidx).mpr hf) h

/-- **(H) is decidable in row 3** for a programme with finitely many indices, listed in `idx`
(row 3 of Table 5 of Theorem 7.12, RES-082): by the check of `H_{2h}` for the computed bound
`h`. -/
def decideSatisfiesHOfFlatPartners {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hP : FlatPartners P R) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ ((summaryCheck_iff P R z hidx
    (heightBound P R idx + heightBound P R idx)).trans
      (hP.satisfiesH_iff z (heightsAtMost_heightBound hidx)).symm)

variable (P R)

/-- **The decision of (H) in row 3 on a list of every index**: `flatDecision` on the list of
`idx`, whose answers need no further hypothesis (`flatDecisionOn_eq_none_iff`,
`flatDecisionOn_eq_some_iff`). -/
def flatDecisionOn (idx : IndexList ι) : Option Bool :=
  flatDecision P R z idx.list

variable {P R}

/-- **`flatDecisionOn` says when it does not apply**: it returns `none` exactly when `P` does not
have flat partners on `R`. -/
theorem flatDecisionOn_eq_none_iff (idx : IndexList ι) :
    flatDecisionOn P R z idx = none ↔ ¬ FlatPartners P R :=
  flatDecision_eq_none_iff z idx.mem_list

/-- **`flatDecisionOn` decides (H) in row 3** (Theorem 7.12, RES-082, row 3 of its Table 5): it
returns `some v` exactly when `P` has flat partners on `R` and `v` says whether `P` satisfies (H)
on `R`. -/
theorem flatDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    flatDecisionOn P R z idx = some v ↔ FlatPartners P R ∧ (v = true ↔ SatisfiesH P R) :=
  flatDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
