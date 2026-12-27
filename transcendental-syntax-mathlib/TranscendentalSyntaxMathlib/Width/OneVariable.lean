import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import TranscendentalSyntax.Terms.Unification.StagedUnification
import TranscendentalSyntaxMathlib.Unification.UnifierHeight
import TranscendentalSyntaxMathlib.Width.GradedDecision
import TranscendentalSyntaxMathlib.Width.OneVariablePumping
import TranscendentalSyntaxMathlib.Width.PureArgumentsDecision
import TranscendentalSyntaxMathlib.Width.StepCycleDecision

/-!
# Row 6 of Theorem 7.12: one variable

Paper IV (Resources), Theorem 7.12 *Decidable fragments* (RES-082), row 6 of its Table 5, with
the proof of Appendix A.6, "Row 6: one variable", part *Shortening*: when each argument on `R`
has at most one variable, which may occur several times, (H) is decidable.

* **The free graph** (`freeGraph`): the variables of a matching, with an edge between two
  different variables joined by a free link (`FreeLink`). A variable *reaches a low value*
  (`ReachesLow`) when its component has a value that is not high; `leastLength`, the paper's
  `n_0`, is the least length of the words of the values in its component.
* **The shortened unifier** (`shortUnifier`): from a ground solution `σ` of a matching, keep the
  values in the components that reach a low value, and in each other component drop from each
  word its last `leastLength` letters, with the symbol `z` in place of the base, the paper's
  `nil`. It solves the matching (`solves_shortUnifier`): across a free link in such a component
  the words differ by the factors of the link's term, and so do the shortened words
  (`shortUnifier_push`); every other link has values that are not high, which are kept.
* **Its heights** (`height_shortUnifier_le`): under (H), at most `3h + (1 + |S|) h²`, where `h`
  bounds the heights of the arguments on `R` and `S` lists the positions on `R`: a high value
  that reaches a low value has at most `h + |S| h` letters over a base that is not high
  (`word_le_of_path_low`), and a shortened word has at most `|S| h` letters (`rise_le`).
* **The theorem** (`oneVariable_satisfiesH_iff`): in row 6, (H) holds exactly when `H_d` holds for
  `d = 4h + (1 + |pos|) h²` (`oneVariableBoundOf`), with `h` and `|pos|` computed from the clauses:
  `h = hgt(P)` and `|pos|` the number of positions on `R` (`oneVariableBoundOf_eq`).
* **The decision** (`oneVariableB_iff`, `oneVariableDecision_eq_none_iff`,
  `oneVariableDecision_eq_some_iff`, and `oneVariableDecisionOn` on a list of every index):
  whether `P` lies in row 6 is read from the clauses, and (H) is then the check of Proposition
  7.5(2) at `d`.

**Differences from the paper.** The bound `4h + (1 + |pos|) h²` is not the paper's
`d_6(P) = m_6 + (n_6 + 2) h_6`. The paper sorts the links into free and fixed ones through a
principal unifier, calls a value high when its size is more than `m_6`, and pumps a letter automaton
with `n_6` states. Here two term lemmas of the Lean proof, the comparison from the root
(`OneVarTerm.eq_or_subst_eq`) and equal values at one argument (`OneVarTerm.exists_subst_eq_of_ne`),
replace the principal-unifier step and the second case of Lemma "Right factors"; heights above `3h`
replace sizes above `m_6`; the factorisation of a term in `y` is chosen, not shown unique; and the
words of the values are pumped directly, labelled by the positions on `R`. The paper's bound
`d_6(P)`, its letter automaton and the cost of the decision are not formalised.

Uses, from the core: `Clause`, `FiniteUnification.compose`, `FiniteUnification.Solves`,
`FiniteUnification.Solves.compose`, `Literal.arg`, `Literal.symbol`, `ProtectedFork.height`, `slot`;
`Interaction` with `argument_eq_some`, `equations`, `instances`, `links` and `solves_equations_iff`;
`Occurrence` with `inst` and `pos`; `Term` with `symbol` and `vars`. From this package:
`Unification/UnifierHeight.lean` (`Unifiers.absent_subst_symbol`), `Width/CycleRankOne.lean`
(`positionCount`), `Width/GradedDecision.lean` (`argumentsOnR`, `heightBound`,
`heightsAtMost_heightBound` and `mem_argumentsOnR`), `Width/Matchings.lean` (`HeightsAtMost`, `hgt`,
`IsMatching`, `IsMatching.partners`, `SatisfiesH`, `SatisfiesHeight` and
`SatisfiesHeight.satisfiesH`), `Width/OneVariableLinks.lean` (`argY`, `height_argY_le_of_literalAt`,
`IsFree`, `IsLetter.height_le`, `link_subst_eq`, `OneVariable`, `OneVarTerm.factorsOf`,
`OneVarTerm.height_le_of_not_hasVar`, `OneVarTerm.height_le_of_not_mul_eq`,
`OneVarTerm.prod_factorsOf`, `PositionOn.height_argY_le`, `subst_rename_eq` and `varAt`),
`Width/OneVariablePumping.lean` (`FreeLink`, `FreeLink.symm`, `FreeLinkAt`, `FreeLinkAt.words`,
`rise_le` and `word_le_of_path_low`), `Width/OneVariableTerms.lean` (`OneVarTerm` with `HasVar`,
`height_subst_le`, `height_subst_prod_le`, `mul`, `prod`, `prod_append`, `subst`,
`subst_eq_of_not_hasVar` and `subst_mul`), `Width/OneVariableWords.lean` (`base`, `height_le_word`,
`High`, `isLetter_of_mem_word`, `OneVarTerm.absent_subst` and `word`),
`Width/PureArgumentsDecision.lean` (`heightBound_eq_hgt`), `Width/RouteFlows.lean`
(`exists_of_literal_eq_some`, `literal_eq_literalAt` and `PositionOn`),
`Width/ShiftGradedHypothesis.lean` (`IndexList` with `list` and `mem_list`),
`Width/StepCycleDecision.lean` (`length_positionsOnRList`, `mem_positionsOnRList`,
`positionCountOf`, `positionCountOf_eq` and `positionsOnRList`) and `Width/TreeSummaries.lean`
(`summaryCheck` and `summaryCheck_iff`). From Mathlib: `Fintype`, `Nat.find`, `Nat.find_min'`,
`Nat.find_spec`, `Set.mem_Iic`; `SimpleGraph` with `Adj.reachable`, `fromRel`, `fromRel_adj`,
`Reachable`, `Reachable.refl`, `Reachable.symm`, `Reachable.trans`, `Walk.adj_getVert_succ`,
`Walk.bypass`, `Walk.bypass_isPath`, `Walk.getVert`, `Walk.getVert_length`, `Walk.getVert_zero`,
`Walk.IsPath.getVert_injOn` and `Walk.length`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification OneVarTerm

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## The free graph and the shortened unifier -/

section Shortening

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (Γ : TranscendentalSyntax.Interaction ι)

/-- **The free graph** of a matching (Paper IV, Appendix A.6, row 6, *Shortening*): the
variables, with an edge between two different variables joined by a free link. -/
def freeGraph : SimpleGraph Nat :=
  SimpleGraph.fromRel (FreeLink P R Γ)

variable (h : Nat) (σ : Nat → Term Symbol)

/-- **A variable that reaches a low value** (row 6, *Shortening*): a variable whose component in
the free graph has a value under `σ` that is not high. -/
def ReachesLow (v : Nat) : Prop :=
  ∃ w, (freeGraph P R Γ).Reachable v w ∧ ¬ High h (σ w)

open Classical in
/-- **The least length of a word in a component** (row 6, *Shortening*, the paper's `n_0`): the
least length of the words of the values under `σ` of the variables that `v` reaches in the free
graph. -/
noncomputable def leastLength (v : Nat) : Nat :=
  Nat.find (p := fun n => ∃ w, (freeGraph P R Γ).Reachable v w ∧
    (word P R h (σ w)).length = n) ⟨_, v, SimpleGraph.Reachable.refl v, rfl⟩

open Classical in
/-- **The shortened unifier** (row 6, *Shortening*): the value under `σ` of a variable that
reaches a low value; for any other variable, the word of its value without its last
`leastLength` letters, with the symbol `z` in place of the base. -/
noncomputable def shortUnifier (z : Symbol) (v : Nat) : Term Symbol :=
  if ReachesLow P R Γ h σ v then σ v
  else (prod ((word P R h (σ v)).take
    ((word P R h (σ v)).length - leastLength P R Γ h σ v))).subst (.symbol z)

end Shortening

section Lemmas

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {h : Nat} {σ : Nat → Term Symbol} {z : Symbol} {v w : Nat}

/-- Two variables joined by a free link reach each other in the free graph. -/
theorem FreeLink.reachable (hl : FreeLink P R Γ v w) : (freeGraph P R Γ).Reachable v w := by
  by_cases hvw : v = w
  · subst hvw
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hvw, Or.inl hl⟩)

/-- A value of height at most `3h` is not high. -/
theorem not_high_of_le {g : Term Symbol} (hg : ProtectedFork.height g ≤ 3 * h) : ¬ High h g :=
  Nat.not_lt.mpr hg

/-- A variable whose own value is not high reaches a low value. -/
theorem reachesLow_of_not_high (hv : ¬ High h (σ v)) : ReachesLow P R Γ h σ v :=
  ⟨v, SimpleGraph.Reachable.refl v, hv⟩

/-- A variable that reaches one that reaches a low value reaches it too. -/
theorem ReachesLow.of_reachable (hr : (freeGraph P R Γ).Reachable v w)
    (hw : ReachesLow P R Γ h σ w) : ReachesLow P R Γ h σ v := by
  obtain ⟨x, hx, hl⟩ := hw
  exact ⟨x, hr.trans hx, hl⟩

/-- In a component that reaches no low value, every value is high. -/
theorem high_of_not_reachesLow (hv : ¬ ReachesLow P R Γ h σ v)
    (hr : (freeGraph P R Γ).Reachable v w) : High h (σ w) := by
  by_contra hw
  exact hv ⟨w, hr, hw⟩

/-- The least length of a word in the component of `v` is at most the length of the word of the
value of any variable that `v` reaches. -/
theorem leastLength_le (hr : (freeGraph P R Γ).Reachable v w) :
    leastLength P R Γ h σ v ≤ (word P R h (σ w)).length := by
  classical
  unfold leastLength
  exact Nat.find_min' _ ⟨w, hr, rfl⟩

/-- The least length of a word in the component of `v` is the length of the word of the value of
a variable that `v` reaches. -/
theorem exists_leastLength (v : Nat) : ∃ w, (freeGraph P R Γ).Reachable v w ∧
    (word P R h (σ w)).length = leastLength P R Γ h σ v := by
  classical
  unfold leastLength
  exact Nat.find_spec (p := fun n => ∃ w, (freeGraph P R Γ).Reachable v w ∧
    (word P R h (σ w)).length = n) _

/-- Two variables that reach each other have the same least length of a word. -/
theorem leastLength_eq (hr : (freeGraph P R Γ).Reachable v w) :
    leastLength P R Γ h σ v = leastLength P R Γ h σ w := by
  obtain ⟨x, hx, hxl⟩ := exists_leastLength (P := P) (R := R) (Γ := Γ) (h := h) (σ := σ) v
  obtain ⟨y, hy, hyl⟩ := exists_leastLength (P := P) (R := R) (Γ := Γ) (h := h) (σ := σ) w
  apply Nat.le_antisymm
  · rw [← hyl]
    exact leastLength_le (hr.trans hy)
  · rw [← hxl]
    exact leastLength_le (hr.symm.trans hx)

/-- The shortened unifier keeps the value of a variable that reaches a low value. -/
theorem shortUnifier_of_reachesLow (hv : ReachesLow P R Γ h σ v) :
    shortUnifier P R Γ h σ z v = σ v := by
  unfold shortUnifier
  split
  · rfl
  · contradiction

/-- The shortened unifier at a variable that reaches no low value. -/
theorem shortUnifier_of_not_reachesLow (hv : ¬ ReachesLow P R Γ h σ v) :
    shortUnifier P R Γ h σ z v = (prod ((word P R h (σ v)).take
      ((word P R h (σ v)).length - leastLength P R Γ h σ v))).subst (.symbol z) := by
  unfold shortUnifier
  split
  · contradiction
  · rfl

/-- **The shortened values across a free link** (row 6, *Shortening*): in a component that reaches
no low value, when the word of the value of `w` is that of `v` with the factors of `ψ` pushed on
it, the shortened value of `w` is `ψ` applied to that of `v`, as the two words lose the same
number of letters. -/
theorem shortUnifier_push (hv : ¬ ReachesLow P R Γ h σ v) (hr : (freeGraph P R Γ).Reachable v w)
    {ψ : OneVarTerm Symbol} (hψ : ψ.HasVar)
    (he : word P R h (σ w) = factorsOf ψ ++ word P R h (σ v)) :
    shortUnifier P R Γ h σ z w = ψ.subst (shortUnifier P R Γ h σ z v) := by
  have hw : ¬ ReachesLow P R Γ h σ w := fun hw => hv (hw.of_reachable hr)
  have hn := leastLength_le (P := P) (R := R) (Γ := Γ) (h := h) (σ := σ)
    (SimpleGraph.Reachable.refl v)
  rw [shortUnifier_of_not_reachesLow hw, shortUnifier_of_not_reachesLow hv, ← leastLength_eq hr,
    he, List.length_append, Nat.add_sub_assoc hn, List.take_length_add_append, prod_append,
    subst_mul, prod_factorsOf hψ]

/-- **A path in the free graph** (row 6, *Shortening*): two variables that reach each other are
the ends of a path of free links that does not turn back, all of whose variables the first
reaches. -/
theorem exists_freePath (hr : (freeGraph P R Γ).Reachable v w) :
    ∃ (u : Nat → Nat) (T : Nat), u 0 = v ∧ u T = w ∧
      (∀ t < T, FreeLink P R Γ (u t) (u (t + 1))) ∧ (∀ t, t + 2 ≤ T → u t ≠ u (t + 2)) ∧
        ∀ t ≤ T, (freeGraph P R Γ).Reachable v (u t) := by
  obtain ⟨p⟩ := hr
  have hq := p.bypass_isPath
  refine ⟨p.bypass.getVert, p.bypass.length, p.bypass.getVert_zero, p.bypass.getVert_length,
    fun t ht => ?_, fun t ht he => ?_, fun t ht => ?_⟩
  · obtain ⟨-, hl | hl⟩ := (SimpleGraph.fromRel_adj _ _ _).mp (p.bypass.adj_getVert_succ ht)
    · exact hl
    · exact hl.symm
  · have := hq.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr ht) he
    omega
  · induction t with
    | zero => rw [p.bypass.getVert_zero]
    | succ t ih => exact (ih (by omega)).trans (p.bypass.adj_getVert_succ (by omega)).reachable

/-- **The shortened unifier solves each link** (row 6, *Shortening*): a link between two ground
arguments, or between one with a variable and a ground one, or not free, has values that are not
high, which are kept; across a free link, the values in a component that reaches a low value are
kept, and the shortened values of another component differ by the link's term
(`shortUnifier_push`). -/
theorem link_shortUnifier (hP : OneVariable P R) (hH : HeightsAtMost P R h)
    (hΓ : IsMatching P R Γ) (hσ : Solves (Γ.equations P) σ) {o o' : Occurrence}
    (hl : (o, o') ∈ Γ.links) {j j' : ι} (hj : Γ.instances[o.inst]? = some j)
    (hj' : Γ.instances[o'.inst]? = some j') :
    (argY P j o.pos).subst (shortUnifier P R Γ h σ z (slot o.inst (varAt P j o.pos))) =
      (argY P j' o'.pos).subst (shortUnifier P R Γ h σ z (slot o'.inst (varAt P j' o'.pos))) := by
  have he := link_subst_eq hP hΓ hσ hl hj hj'
  obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners _ hl
  have hR' : R b.symbol := hc.2.1 ▸ hR
  rw [literal_eq_literalAt hj] at ha
  rw [literal_eq_literalAt hj'] at hb
  have hp : PositionOn P R j o.pos := ⟨a, ha, hR⟩
  have hp' : PositionOn P R j' o'.pos := ⟨b, hb, hR'⟩
  have hu := hp.height_argY_le hH
  have hu' := hp'.height_argY_le hH
  generalize hx : slot o.inst (varAt P j o.pos) = x at he ⊢
  generalize hy : slot o'.inst (varAt P j' o'.pos) = y at he ⊢
  by_cases hv : (argY P j o.pos).HasVar
  · by_cases hv' : (argY P j' o'.pos).HasVar
    · by_cases hf : (∃ ψ, IsFree P j o.pos j' o'.pos ψ) ∨ ∃ ψ, IsFree P j' o'.pos j o.pos ψ
      · have hfl : FreeLinkAt P R Γ x y o o' j j' :=
          ⟨Or.inl hl, hj, hj', hp, hp', hv, hv', hf, hx.symm, hy.symm⟩
        have hr := FreeLink.reachable ⟨o, o', j, j', hfl⟩
        by_cases hlow : ReachesLow P R Γ h σ x
        · rw [shortUnifier_of_reachesLow hlow,
            shortUnifier_of_reachesLow (hlow.of_reachable hr.symm)]
          exact he
        · have hhx := high_of_not_reachesLow hlow (SimpleGraph.Reachable.refl x)
          have hhy := high_of_not_reachesLow hlow hr
          rcases (hfl.words hP hH hΓ hσ hhx hhy).1 with ⟨ψ, hψ, -, hf', hw⟩ | ⟨ψ, hψ, -, hf', hw⟩
          · rw [shortUnifier_push hlow hr hψ hw, hf', subst_mul]
          · have hlowy : ¬ ReachesLow P R Γ h σ y := fun h' => hlow (h'.of_reachable hr)
            rw [shortUnifier_push hlowy hr.symm hψ hw, hf', subst_mul]
      · have hnf : ∀ φ, argY P j' o'.pos ≠ (argY P j o.pos).mul φ := fun φ h' =>
          hf (Or.inl ⟨φ, h'⟩)
        have hnf' : ∀ φ, argY P j o.pos ≠ (argY P j' o'.pos).mul φ := fun φ h' =>
          hf (Or.inr ⟨φ, h'⟩)
        obtain ⟨h₁, h₂⟩ := height_le_of_not_mul_eq hu hu' hv hv' hnf hnf' he
        rw [shortUnifier_of_reachesLow (reachesLow_of_not_high (not_high_of_le h₁)),
          shortUnifier_of_reachesLow (reachesLow_of_not_high (not_high_of_le h₂))]
        exact he
    · have h₁ := height_le_of_not_hasVar hv hv' he
      rw [shortUnifier_of_reachesLow (v := x) (reachesLow_of_not_high (not_high_of_le (by omega))),
        subst_eq_of_not_hasVar hv' _ (σ y)]
      exact he
  · by_cases hv' : (argY P j' o'.pos).HasVar
    · have h₁ := height_le_of_not_hasVar hv' hv he.symm
      rw [shortUnifier_of_reachesLow (v := y) (reachesLow_of_not_high (not_high_of_le (by omega))),
        subst_eq_of_not_hasVar hv _ (σ x)]
      exact he
    · rw [subst_eq_of_not_hasVar hv _ (σ x), subst_eq_of_not_hasVar hv' _ (σ y)]
      exact he

/-- **The shortened unifier solves the matching** (row 6, *Shortening*). -/
theorem solves_shortUnifier (hP : OneVariable P R) (hH : HeightsAtMost P R h)
    (hΓ : IsMatching P R Γ) (hσ : Solves (Γ.equations P) σ) :
    Solves (Γ.equations P) (shortUnifier P R Γ h σ z) := by
  refine Interaction.solves_equations_iff.mpr fun l hl s t hs ht => ?_
  obtain ⟨a, ha, rfl⟩ := Interaction.argument_eq_some.mp hs
  obtain ⟨b, hb, rfl⟩ := Interaction.argument_eq_some.mp ht
  obtain ⟨j, hj, ha'⟩ := exists_of_literal_eq_some ha
  obtain ⟨j', hj', hb'⟩ := exists_of_literal_eq_some hb
  obtain ⟨a₁, b₁, ha₁, hb₁, hR, hc⟩ := hΓ.partners _ hl
  rw [ha, Option.some.injEq] at ha₁
  rw [hb, Option.some.injEq] at hb₁
  subst ha₁ hb₁
  have hR' : R b.symbol := hc.2.1 ▸ hR
  rw [subst_rename_eq hP ha' hR, subst_rename_eq hP hb' hR']
  exact link_shortUnifier hP hH hΓ hσ hl hj hj'

/-- **The heights of the shortened unifier** (row 6, *Shortening*): under (H), every value of the
shortened unifier has height at most `3h + (1 + |S|) h²`. A kept high value reaches a low value
along a path of free links, so it has at most `h + |S| h` letters over a base that is not high
(`word_le_of_path_low`); a shortened word has at most `|S| h` letters, as the word of the value
rises by at most `|S| h` letters from the shortest word of its component (`rise_le`). -/
theorem height_shortUnifier_le (hP : OneVariable P R) (hH : HeightsAtMost P R h)
    (hS : SatisfiesH P R) {S : List (ι × Nat)} (hSp : ∀ j p, PositionOn P R j p → (j, p) ∈ S)
    (hΓ : IsMatching P R Γ) (hσ : Solves (Γ.equations P) σ) (v : Nat) :
    ProtectedFork.height (shortUnifier P R Γ h σ z v) ≤ 3 * h + (1 + S.length) * h * h := by
  by_cases hv : ReachesLow P R Γ h σ v
  · rw [shortUnifier_of_reachesLow hv]
    by_cases hhv : High h (σ v)
    · obtain ⟨w, hr, hw⟩ := hv
      obtain ⟨u, T, hu0, huT, hadj, hturn, -⟩ := exists_freePath hr
      have h0 : High h (σ (u 0)) := by rw [hu0]; exact hhv
      have hT : ¬ High h (σ (u T)) := by rw [huT]; exact hw
      obtain ⟨hl, hb⟩ := word_le_of_path_low hP hH hS hSp hΓ hσ hadj hturn h0 hT
      rw [hu0] at hl hb
      have h₁ := height_le_word hH (σ v)
      have h₂ : (word P R h (σ v)).length * h ≤ (h + S.length * h) * h :=
        Nat.mul_le_mul_right _ hl
      have h₃ : ProtectedFork.height (base P R h (σ v)) ≤ 3 * h := Nat.le_of_not_lt hb
      have h₄ : (h + S.length * h) * h = (1 + S.length) * h * h := by ring
      omega
    · exact Nat.le_trans (Nat.le_of_not_lt hhv) (Nat.le_add_right _ _)
  · rw [shortUnifier_of_not_reachesLow hv]
    obtain ⟨w, hr, hwl⟩ := exists_leastLength (P := P) (R := R) (Γ := Γ) (h := h) (σ := σ) v
    obtain ⟨u, T, hu0, huT, hadj, hturn, hreach⟩ := exists_freePath hr.symm
    have hhigh : ∀ t ≤ T, High h (σ (u t)) := fun t ht =>
      high_of_not_reachesLow hv (hr.trans (hreach t ht))
    have hrise := rise_le hP hH hS hSp hΓ hσ hadj hturn hhigh
    rw [hu0, huT, hwl] at hrise
    have h₁ := height_subst_prod_le (k := h) (Term.symbol z) (l := (word P R h (σ v)).take
      ((word P R h (σ v)).length - leastLength P R Γ h σ v))
      fun φ hφ => (isLetter_of_mem_word (List.mem_of_mem_take hφ)).height_le hH
    have h₂ : ((word P R h (σ v)).take
        ((word P R h (σ v)).length - leastLength P R Γ h σ v)).length ≤ S.length * h := by
      rw [List.length_take]
      omega
    have h₃ : ProtectedFork.height (Term.symbol z : Term Symbol) = 0 := rfl
    have h₄ : S.length * h * h ≤ (1 + S.length) * h * h :=
      Nat.mul_le_mul_right h (Nat.mul_le_mul_right h (Nat.le_add_left _ _))
    have h₅ := Nat.mul_le_mul_right h h₂
    omega

end Lemmas

/-! ## The theorem -/

section Theorem

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] [DecidableEq ι]

variable (P R) in
/-- **The bound of row 6**, computed from the clauses of the indices in `idx`:
`4h + (1 + |pos|) h²` for `h` the largest height of an argument on `R` (`heightBound`) and `|pos|`
the number of positions on `R` (`positionCountOf`). It is not the paper's `d_6(P)`. -/
def oneVariableBoundOf (idx : List ι) : Nat :=
  4 * heightBound P R idx +
    (1 + positionCountOf P R idx) * heightBound P R idx * heightBound P R idx

/-- **The bound of row 6 is computed**: when `idx` lists every index, `oneVariableBoundOf` is
`4h + (1 + |pos|) h²` for `h = hgt(P)` and `|pos|` the number of positions on `R`. -/
theorem oneVariableBoundOf_eq [Fintype ι] {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    oneVariableBoundOf P R idx = 4 * hgt P R + (1 + positionCount P R) * hgt P R * hgt P R := by
  rw [oneVariableBoundOf, heightBound_eq_hgt hidx, positionCountOf_eq hidx]

/-- **Row 6 of Theorem 7.12** (RES-082, row 6 of its Table 5; Paper IV, Appendix A.6, "Row 6: one
variable"): when each argument on `R` has at most one variable, (H) holds exactly when `H_d`
holds for `d = 4h + (1 + |pos|) h²` (`oneVariableBoundOf`), with `h` and `|pos|` computed from
the clauses of the indices in `idx` (`oneVariableBoundOf_eq`). A ground solution of a matching,
which (H) gives, is shortened (`shortUnifier`) into one within height `d` (`solves_shortUnifier`,
`height_shortUnifier_le`). Any symbol `z` serves, as the paper's nil; it need not be fresh. The
bound is not the paper's `d_6(P)`. -/
theorem oneVariable_satisfiesH_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (z : Symbol)
    (hP : OneVariable P R) :
    SatisfiesH P R ↔ SatisfiesHeight P R (oneVariableBoundOf P R idx) := by
  refine ⟨fun hS Γ hΓ => ?_, SatisfiesHeight.satisfiesH⟩
  obtain ⟨θ, hθ⟩ := hS Γ hΓ
  have hH := heightsAtMost_heightBound (P := P) (R := R) hidx
  have hSp : ∀ j p, PositionOn P R j p → (j, p) ∈ positionsOnRList P R idx :=
    fun j p hp => mem_positionsOnRList.mpr ⟨hidx j, hp⟩
  have hσ : Solves (Γ.equations P) (compose θ fun _ => .symbol z) := hθ.compose _
  refine ⟨shortUnifier P R Γ (heightBound P R idx) (compose θ fun _ => .symbol z) z,
    solves_shortUnifier hP hH hΓ hσ, fun x y => ?_, fun o a ha hR => ?_⟩
  · by_cases hx : ReachesLow P R Γ (heightBound P R idx) (compose θ fun _ => .symbol z) x
    · rw [shortUnifier_of_reachesLow hx]
      exact Unifiers.absent_subst_symbol z y (θ x)
    · rw [shortUnifier_of_not_reachesLow hx]
      exact OneVarTerm.absent_subst (x := y) (g := .symbol z) trivial _
  · obtain ⟨j, -, ha'⟩ := exists_of_literal_eq_some ha
    rw [subst_rename_eq hP ha' hR]
    have h₁ := height_subst_le (shortUnifier P R Γ (heightBound P R idx)
      (compose θ fun _ => .symbol z) z (slot o.inst (varAt P j o.pos))) (argY P j o.pos)
    have h₂ := height_argY_le_of_literalAt hH ha' hR
    have h₃ := height_shortUnifier_le (z := z) hP hH hS hSp hΓ hσ (slot o.inst (varAt P j o.pos))
    rw [length_positionsOnRList] at h₃
    show _ ≤ 4 * heightBound P R idx +
      (1 + positionCountOf P R idx) * heightBound P R idx * heightBound P R idx
    omega

end Theorem

/-! ## The decision -/

section Clauses

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] (idx : List ι)

/-- **Whether `P` lies in row 6**, read from the clauses of the indices in `idx`: every argument
on `R` has at most one variable, which may occur several times. -/
def oneVariableB : Bool :=
  idx.all fun j => (argumentsOnR P R j).all fun t => decide (∀ x ∈ t.vars, ∀ x' ∈ t.vars, x = x')

variable {P R idx}

/-- **The check of row 6 is correct**: when `idx` lists every index, `oneVariableB` passes exactly
when `P` lies in row 6. -/
theorem oneVariableB_iff (hidx : ∀ j, j ∈ idx) : oneVariableB P R idx = true ↔ OneVariable P R := by
  simp only [oneVariableB, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i a ha hR
    exact h i (hidx i) a.arg (mem_argumentsOnR.mpr ⟨a, ha, hR, rfl⟩)
  · intro h j _ t ht
    obtain ⟨a, ha, hR, rfl⟩ := mem_argumentsOnR.mp ht
    exact h j a ha hR

/-- **Whether `P` lies in row 6 is decidable**, for a programme with finitely many indices, listed
in `idx`: by `oneVariableB`, through `decidable_of_iff`. -/
def decideOneVariable (hidx : ∀ j, j ∈ idx) : Decidable (OneVariable P R) :=
  decidable_of_iff _ (oneVariableB_iff hidx)

end Clauses

section Decision

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq Symbol]
  [DecidableEq ι] (z : Symbol)

/-- **The decision of (H) in row 6**: `none` when `P` does not lie in row 6, and otherwise the
check of `H_d` of Proposition 7.5(2) at `d = oneVariableBoundOf P R idx`. The symbol `z` plays
the paper's `nil`. The answers mean this only when `idx` lists every index;
`oneVariableDecisionOn` takes the list with the proof that it lists every index. -/
def oneVariableDecision (idx : List ι) : Option Bool :=
  if oneVariableB P R idx then some (summaryCheck P R z idx (oneVariableBoundOf P R idx)) else none

variable {P R}

/-- **(H) in row 6 is a check of `H_d`**: for a programme of row 6 with its indices listed in
`idx`, the check of Proposition 7.5(2) at `d = oneVariableBoundOf P R idx` passes exactly when
`P` satisfies (H) on `R`. -/
theorem oneVariable_summaryCheck_iff {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hP : OneVariable P R) :
    summaryCheck P R z idx (oneVariableBoundOf P R idx) = true ↔ SatisfiesH P R := by
  rw [summaryCheck_iff P R z hidx]
  exact (oneVariable_satisfiesH_iff hidx z hP).symm

/-- **(H) is decidable in row 6**, for a programme with finitely many indices, listed in `idx`: by
the check of `H_d` at `d = oneVariableBoundOf P R idx`. -/
def decideSatisfiesHOfOneVariable {idx : List ι} (hidx : ∀ j, j ∈ idx) (hP : OneVariable P R) :
    Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (oneVariable_summaryCheck_iff z hidx hP)

/-- **`oneVariableDecision` says when it does not apply**: it returns `none` exactly when `P` does
not lie in row 6. -/
theorem oneVariableDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    oneVariableDecision P R z idx = none ↔ ¬ OneVariable P R := by
  unfold oneVariableDecision
  split
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun h' => absurd ((oneVariableB_iff hidx).mp h) h'⟩
  · rename_i h
    exact ⟨fun _ hr => h ((oneVariableB_iff hidx).mpr hr), fun _ => rfl⟩

/-- **`oneVariableDecision` decides (H) in row 6** (Theorem 7.12, RES-082, row 6 of its Table 5,
the decision of (H) and of whether `P` lies in the row): it returns `some v` exactly when `P`
lies in row 6 and `v` says whether `P` satisfies (H) on `R`. -/
theorem oneVariableDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    oneVariableDecision P R z idx = some v ↔ OneVariable P R ∧ (v = true ↔ SatisfiesH P R) := by
  unfold oneVariableDecision
  split
  · rename_i h
    have hr := (oneVariableB_iff hidx).mp h
    rw [Option.some.injEq, ← oneVariable_summaryCheck_iff z hidx hr]
    exact ⟨fun hv => ⟨hr, by rw [hv]⟩, fun ⟨_, hv⟩ => Bool.eq_iff_iff.mpr hv.symm⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun ⟨hr, _⟩ => absurd ((oneVariableB_iff hidx).mpr hr) h⟩

variable (P R)

/-- **The decision of (H) in row 6 on a list of every index**: `oneVariableDecision` on the list
of `idx`, whose answers need no further hypothesis (`oneVariableDecisionOn_eq_none_iff`,
`oneVariableDecisionOn_eq_some_iff`). -/
def oneVariableDecisionOn (idx : IndexList ι) : Option Bool :=
  oneVariableDecision P R z idx.list

variable {P R}

/-- **`oneVariableDecisionOn` says when it does not apply**: it returns `none` exactly when `P`
does not lie in row 6. -/
theorem oneVariableDecisionOn_eq_none_iff (idx : IndexList ι) :
    oneVariableDecisionOn P R z idx = none ↔ ¬ OneVariable P R :=
  oneVariableDecision_eq_none_iff z idx.mem_list

/-- **`oneVariableDecisionOn` decides (H) in row 6** (Theorem 7.12, RES-082, row 6 of its Table
5): it returns `some v` exactly when `P` lies in row 6 and `v` says whether `P` satisfies (H) on
`R`. -/
theorem oneVariableDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    oneVariableDecisionOn P R z idx = some v ↔ OneVariable P R ∧ (v = true ↔ SatisfiesH P R) :=
  oneVariableDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
