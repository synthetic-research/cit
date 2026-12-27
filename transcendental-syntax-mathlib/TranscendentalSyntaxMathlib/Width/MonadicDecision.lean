import TranscendentalSyntaxMathlib.Width.Monadic

/-!
# The decision of row 7

The decision of (H) in row 7 of Theorem 7.12 (RES-082) of Paper IV (Resources), for given
letters: whether the letters are letters, whether `P` lies in row 7 for them, and then the check
of `H_d` of Proposition 7.5(2) at the bound of row 7.

* **Letters** (`OneVarTerm.hasVarB`, `commonB`, `lettersB`, `lettersB_iff`): whether `y` occurs
  in each term, whether two terms have a common value, read from the core's unifier on the two
  terms in apart variables, and whether a list is a list of letters.
* **Row 7** (`monadicVarB`, `monadicKeyB`, `monadicB`, `monadicB_iff`): whether the core's
  unifier of each ordered pair of partners binds each variable to a ground term or to a term
  with one variable that is a product of letters, read with the search for words
  (`OneVarTerm.wordIn`).
* **The decision** (`monadicDecision`, `monadicDecision_eq_none_iff`,
  `monadicDecision_eq_some_iff`, `monadicDecisionOn`): `none` when the list is no list of letters
  or `P` does not lie in row 7 for it, and otherwise whether `P` satisfies (H) on `R`.

The ordered pairs of partners are those of `partnerKeysOf`: the pairs of positions on `R` with
opposite signs and one symbol on which the core's unifier succeeds (`partnerB_iff`); a pair on
which it fails is no pair of partners (`pairUnifier_isSome_iff`) and is skipped.

Uses, from the core: `Clause`; `Sign` with `neg` and `pos`; `Term` with `var` and `vars`. From this
package: `Width/Matchings.lean` (`SatisfiesH`), `Width/Monadic.lean` (`monadic_satisfiesH_iff`),
`Width/MonadicBounds.lean` (`mem_partnerKeysOf`, `monadicBoundOf` and `partnerKeysOf`),
`Width/MonadicLevels.lean` (`OneVarTerm.Letters`, `OneVarTerm.Letters.apart`,
`OneVarTerm.Letters.hasVar`, `OneVarTerm.Letters.ne_var`, `OneVarTerm.subst_termSubst`,
`OneVarTerm.wordIn` and `OneVarTerm.wordIn_isSome_iff`), `Width/MonadicLinks.lean`
(`exists_pairUnifier`, `Monadic`, `pairUnifier`, `pairUnifier_isSome_iff`, `sideVar` and
`sideVars`), `Width/OneVariableLinks.lean` (`OneVarTerm.ofTerm`), `Width/OneVariableTerms.lean`
(`OneVarTerm` with `HasVar`, `height`, `pair`, `prod`, `subst`, `symbol` and `var`),
`Width/RouteFlows.lean` (`literalAt`), `Width/ShiftGradedHypothesis.lean` (`IndexList` with `list`
and `mem_list`) and `Width/TreeSummaries.lean` (`summaryCheck` and `summaryCheck_iff`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification OneVarTerm

universe u v

variable {ι : Type u} {Symbol : Type v}

namespace OneVarTerm

/-- **Whether `y` occurs** in a one-variable term. -/
def hasVarB : OneVarTerm Symbol → Bool
  | .var => true
  | .symbol _ => false
  | .pair a b => a.hasVarB || b.hasVarB

/-- `hasVarB` says whether `y` occurs. -/
theorem hasVarB_iff : ∀ {φ : OneVarTerm Symbol}, φ.hasVarB = true ↔ φ.HasVar
  | .var => by simp [hasVarB, HasVar]
  | .symbol _ => by simp [hasVarB, HasVar]
  | .pair a b => by
    simp only [hasVarB, HasVar, Bool.or_eq_true, hasVarB_iff (φ := a), hasVarB_iff (φ := b)]

end OneVarTerm

/-! ## Letters -/

section Letters

variable [DecidableEq Symbol] (z : Symbol)

/-- **Whether two one-variable terms have a common value**: whether the core's unifier succeeds on
the two terms in apart variables, read as the arguments of two literals of the symbol `z` with
opposite signs. -/
def commonB (φ φ' : OneVarTerm Symbol) : Bool :=
  (pairUnifier ⟨.pos, z, φ.subst (.var 0)⟩ ⟨.neg, z, φ'.subst (.var 0)⟩).isSome

variable {z}

/-- **`commonB` says whether two terms have a common value.** -/
theorem commonB_iff {φ φ' : OneVarTerm Symbol} :
    commonB z φ φ' = true ↔ ∃ g g' : Term Symbol, φ.subst g = φ'.subst g' := by
  unfold commonB
  have hs : (Sign.pos : Sign) ≠ Sign.neg := by decide
  rw [pairUnifier_isSome_iff (b := ⟨.pos, z, φ.subst (.var 0)⟩)
    (b' := ⟨.neg, z, φ'.subst (.var 0)⟩) hs rfl]
  constructor
  · rintro ⟨-, -, ρ, τ, h⟩
    exact ⟨ρ 0, τ 0, (subst_termSubst ρ (.var 0) φ).symm.trans
      (h.trans (subst_termSubst τ (.var 0) φ'))⟩
  · rintro ⟨g, g', h⟩
    exact ⟨hs, rfl, fun _ => g, fun _ => g', (subst_termSubst (fun _ => g) (.var 0) φ).trans
      (h.trans (subst_termSubst (fun _ => g') (.var 0) φ').symm)⟩

variable (z) in
/-- **Whether `L` is a list of letters**: `y` occurs in each term, none is `y`, and no two
different ones have a common value. -/
def lettersB (L : List (OneVarTerm Symbol)) : Bool :=
  decide ((∀ φ ∈ L, φ.hasVarB = true ∧ φ ≠ .var) ∧
    ∀ φ ∈ L, ∀ φ' ∈ L, φ = φ' ∨ commonB z φ φ' = false)

/-- **The check of letters is correct.** -/
theorem lettersB_iff {L : List (OneVarTerm Symbol)} : lettersB z L = true ↔ Letters L := by
  rw [lettersB, decide_eq_true_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun φ hφ => hasVarB_iff.mp (h₁ φ hφ).1, fun φ hφ => (h₁ φ hφ).2, ?_⟩
    intro φ hφ φ' hφ' hne g g' he
    rcases h₂ φ hφ φ' hφ' with h | h
    · exact hne h
    · rw [commonB_iff.mpr ⟨g, g', he⟩] at h
      exact Bool.noConfusion h
  · intro hL
    refine ⟨fun φ hφ => ⟨hasVarB_iff.mpr (hL.hasVar φ hφ), hL.ne_var φ hφ⟩,
      fun φ hφ φ' hφ' => ?_⟩
    by_cases he : φ = φ'
    · exact Or.inl he
    · refine Or.inr (Bool.eq_false_iff.mpr fun h => ?_)
      obtain ⟨g, g', hg⟩ := commonB_iff.mp h
      exact hL.apart φ hφ φ' hφ' he g g' hg

end Letters

/-! ## Row 7 -/

section Row

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
  (L : List (OneVarTerm Symbol))

/-- **Whether a binding is ground or monadic**: the unifier `μ` binds the variable `u` of a pair
to a ground term, or to a term with one variable, possibly repeated, which, read in `y`, is a
product of letters of `L`, found by the search for words. -/
def monadicVarB (μ : Nat → Term Symbol) (u : Bool × Nat) : Bool :=
  decide ((μ (sideVar u.1 u.2)).vars = []) ||
    (decide (∀ w ∈ (μ (sideVar u.1 u.2)).vars, ∀ w' ∈ (μ (sideVar u.1 u.2)).vars, w = w') &&
      (wordIn L (ofTerm (μ (sideVar u.1 u.2))).height (ofTerm (μ (sideVar u.1 u.2)))).isSome)

/-- **Whether the pair of a key is monadic**: the core's unifier of its pair binds each variable
of the pair to a ground term or to a product of letters; true when a position holds no literal or
the unifier fails. -/
def monadicKeyB (k : ι × Nat × ι × Nat) : Bool :=
  match literalAt P k.1 k.2.1, literalAt P k.2.2.1 k.2.2.2 with
  | some b, some b' => match pairUnifier b b' with
    | some μ => (sideVars b b').all (monadicVarB L μ)
    | none => true
  | _, _ => true

variable [DecidableEq ι]

/-- **Whether `P` lies in row 7** for the letters `L`, read from the ordered pairs of partners of
the indices in `idx`. -/
def monadicB (idx : List ι) : Bool :=
  (partnerKeysOf P R idx).all (monadicKeyB P L)

variable {P R L}

/-- **The check of a binding is correct**, for letters. -/
theorem monadicVarB_iff (hL : Letters L) {μ : Nat → Term Symbol} {u : Bool × Nat} :
    monadicVarB L μ u = true ↔ ((μ (sideVar u.1 u.2)).vars = [] ∨
      ((∀ w ∈ (μ (sideVar u.1 u.2)).vars, ∀ w' ∈ (μ (sideVar u.1 u.2)).vars, w = w') ∧
        ∃ ws : List (OneVarTerm Symbol), (∀ φ ∈ ws, φ ∈ L) ∧
          prod ws = ofTerm (μ (sideVar u.1 u.2)))) := by
  rw [monadicVarB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    wordIn_isSome_iff hL]

/-- **The check of row 7 is correct**: for letters `L`, when `idx` lists every index, `monadicB`
passes exactly when `P` lies in row 7. -/
theorem monadicB_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (hL : Letters L) :
    monadicB P R L idx = true ↔ Monadic P R L := by
  unfold monadicB
  rw [List.all_eq_true]
  constructor
  · intro h j p j' p' b b' μ hb hb' hR hc hμ u hu
    have hk := h (j, p, j', p') ((mem_partnerKeysOf hidx).mpr ⟨b, b', hb, hb', hR, hc⟩)
    have e : monadicKeyB P L (j, p, j', p') = (sideVars b b').all (monadicVarB L μ) := by
      simp only [monadicKeyB, hb, hb', hμ]
    rw [e, List.all_eq_true] at hk
    exact (monadicVarB_iff hL).mp (hk u hu)
  · intro hP k hk
    obtain ⟨b, b', hb, hb', hR, hc⟩ := (mem_partnerKeysOf hidx).mp hk
    obtain ⟨μ, hμ⟩ := exists_pairUnifier hc
    have e : monadicKeyB P L k = (sideVars b b').all (monadicVarB L μ) := by
      simp only [monadicKeyB, hb, hb', hμ]
    rw [e, List.all_eq_true]
    exact fun u hu => (monadicVarB_iff hL).mpr (hP hb hb' hR hc hμ u hu)

/-- **The condition of row 7 is checked**: the letters are letters and `P` lies in row 7 for them,
when `idx` lists every index. -/
theorem lettersB_and_monadicB_iff (z : Symbol) {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    (lettersB z L && monadicB P R L idx) = true ↔ Letters L ∧ Monadic P R L := by
  rw [Bool.and_eq_true, lettersB_iff]
  exact ⟨fun ⟨hL, hm⟩ => ⟨hL, (monadicB_iff hidx hL).mp hm⟩,
    fun ⟨hL, hP⟩ => ⟨hL, (monadicB_iff hidx hL).mpr hP⟩⟩

/-- **Whether the letters are letters and `P` lies in row 7 is decidable**, for a programme with
finitely many indices, listed in `idx`. -/
def decideMonadic (z : Symbol) {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    Decidable (Letters L ∧ Monadic P R L) :=
  decidable_of_iff _ (lettersB_and_monadicB_iff z hidx)

end Row

/-! ## The decision -/

section Decision

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
  [DecidableEq ι] (z : Symbol) (L : List (OneVarTerm Symbol))

/-- **The decision of (H) in row 7**, for the letters `L`: `none` when `L` is no list of letters or
`P` does not lie in row 7 for them, and otherwise the check of `H_d` of Proposition 7.5(2) at the
bound of row 7, `monadicBoundOf P R L idx`. The symbol `z` plays the paper's `nil`. The answers
mean this only when `idx` lists every index; `monadicDecisionOn` takes the list with the proof
that it lists every index. -/
def monadicDecision (idx : List ι) : Option Bool :=
  if lettersB z L && monadicB P R L idx then
    some (summaryCheck P R z idx (monadicBoundOf P R L idx))
  else none

variable {P R L}

/-- **(H) in row 7 is a check of `H_d`**: for letters `L` and a programme of row 7 with its
indices listed in `idx`, the check of Proposition 7.5(2) at the bound of row 7 passes exactly
when `P` satisfies (H) on `R`. -/
theorem monadic_summaryCheck_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (hL : Letters L)
    (hP : Monadic P R L) :
    summaryCheck P R z idx (monadicBoundOf P R L idx) = true ↔ SatisfiesH P R := by
  rw [summaryCheck_iff P R z hidx]
  exact (monadic_satisfiesH_iff hidx z hL hP).symm

/-- **(H) is decidable in row 7**, for letters `L` and a programme with finitely many indices,
listed in `idx`: by the check of `H_d` at the bound of row 7. -/
def decideSatisfiesHOfMonadic {idx : List ι} (hidx : ∀ j, j ∈ idx) (hL : Letters L)
    (hP : Monadic P R L) : Decidable (SatisfiesH P R) :=
  decidable_of_iff _ (monadic_summaryCheck_iff z hidx hL hP)

/-- **`monadicDecision` says when it does not apply**: it returns `none` exactly when `L` is no
list of letters or `P` does not lie in row 7 for them. -/
theorem monadicDecision_eq_none_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) :
    monadicDecision P R z L idx = none ↔ ¬ (Letters L ∧ Monadic P R L) := by
  unfold monadicDecision
  split
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun h' => absurd ((lettersB_and_monadicB_iff z hidx).mp h) h'⟩
  · rename_i h
    exact ⟨fun _ hr => h ((lettersB_and_monadicB_iff z hidx).mpr hr), fun _ => rfl⟩

/-- **`monadicDecision` decides (H) in row 7** (Theorem 7.12, RES-082, row 7 of its Table 5, the
decision of (H), given the letters): it returns `some v` exactly when `L` is a list of letters, `P`
lies in row 7 for them and `v` says whether `P` satisfies (H) on `R`. -/
theorem monadicDecision_eq_some_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (v : Bool) :
    monadicDecision P R z L idx = some v ↔
      (Letters L ∧ Monadic P R L) ∧ (v = true ↔ SatisfiesH P R) := by
  unfold monadicDecision
  split
  · rename_i h
    have hr := (lettersB_and_monadicB_iff z hidx).mp h
    rw [Option.some.injEq, ← monadic_summaryCheck_iff z hidx hr.1 hr.2]
    exact ⟨fun hv => ⟨hr, by rw [hv]⟩, fun ⟨_, hv⟩ => Bool.eq_iff_iff.mpr hv.symm⟩
  · rename_i h
    exact ⟨fun h' => (nomatch h'),
      fun ⟨hr, _⟩ => absurd ((lettersB_and_monadicB_iff z hidx).mpr hr) h⟩

variable (P R L)

/-- **The decision of (H) in row 7 on a list of every index**: `monadicDecision` on the list of
`idx`, whose answers need no further hypothesis (`monadicDecisionOn_eq_none_iff`,
`monadicDecisionOn_eq_some_iff`). -/
def monadicDecisionOn (idx : IndexList ι) : Option Bool :=
  monadicDecision P R z L idx.list

variable {P R L}

/-- **`monadicDecisionOn` says when it does not apply**: it returns `none` exactly when `L` is no
list of letters or `P` does not lie in row 7 for them. -/
theorem monadicDecisionOn_eq_none_iff (idx : IndexList ι) :
    monadicDecisionOn P R z L idx = none ↔ ¬ (Letters L ∧ Monadic P R L) :=
  monadicDecision_eq_none_iff z idx.mem_list

/-- **`monadicDecisionOn` decides (H) in row 7** (Theorem 7.12, RES-082, row 7 of its Table 5,
given the letters): it returns `some v` exactly when `L` is a list of letters, `P` lies in row 7
for them and `v` says whether `P` satisfies (H) on `R`. -/
theorem monadicDecisionOn_eq_some_iff (idx : IndexList ι) (v : Bool) :
    monadicDecisionOn P R z L idx = some v ↔
      (Letters L ∧ Monadic P R L) ∧ (v = true ↔ SatisfiesH P R) :=
  monadicDecision_eq_some_iff z idx.mem_list v

end Decision

end Matchings
end Contraction
