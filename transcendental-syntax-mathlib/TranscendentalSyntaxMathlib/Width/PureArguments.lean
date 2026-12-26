import TranscendentalSyntaxMathlib.Width.GradedUnifiers
import TranscendentalSyntaxMathlib.Width.HeightDecision
import TranscendentalSyntaxMathlib.Width.LinearArguments
import TranscendentalSyntaxMathlib.Width.PureTerms

/-!
# Row 5: pure arguments

Row 5 ("pure") of Table 5 of Theorem 7.12, "Decidable fragments" (RES-082), of Paper IV
(Resources) at main 56c3623e, Section 7.7, with its proof in Appendix A.6 ("Row 5: pure terms"):
every argument on `R` is ground or *pure*, a term whose leaves are all one variable; a variable is
pure (`IsPure`, `GroundOrPure`, `PureArguments`). The pure terms, their factors and the tails of
ground terms are those of `Width/PureTerms.lean`.

* **The letter programme** (`letterProgramme`, over the symbols `LetterSymbol`, on `letterR R`):
  the paper's `P'`. Each pure argument `φ₁ ⋯ φₙ`, in its variable `y`, becomes
  `a_{φ₁}(⋯ a_{φₙ}(y))`, and each ground argument `φ₁ ⋯ φₙ[g₀/y]`, with its tail `g₀`, becomes
  `a_{φ₁}(⋯ a_{φₙ}(c_{g₀}))` (`toLetters`, `toLetters_pure`, `toLetters_of_ground`); the
  `φᵢ` are irreducible. It has the indices and positions of `P`
  (`literalAt_letterProgramme`, `positionsOnR_letterProgramme`), and lies in row 2
  (`unarySymbols_letterProgramme`).
* **Equations correspond.** A ground unifier for `P` gives one for `P'`, each value written in
  letters (`toLetters_subst_rename`). A unifier for `P'` gives one for `P`, each value read back
  (`fromLetters`, `fromLetters_subst_rename`): the letters `a_φ` of height at most `H` become
  their pure terms, `c_g` becomes `g` for a ground `g` of height at most `H`, and every other rest
  becomes the symbol `z`. So the two programmes have the same partners
  (`complementary_letterLiteral_iff`), the same matchings (`isMatching_letterProgramme_iff`) and
  the same solvable ones (`solvable_letterProgramme_iff`, `satisfiesH_letterProgramme_iff`).
* **The bound.** Every argument of `P'` has at most `2h + 1` nodes, as it has at most `h`
  letters, so `|P'| ≤ |pos|(2h + 1)` (`sizeOnR_letterProgramme_le`). A ground unifier for `P'`
  within height `d` gives one for `P` within height `h d + h` (`height_fromLetters_le`,
  `SatisfiesHeight.of_letterProgramme`).
* **Row 5** (`pureArguments_satisfiesH_iff`, and `pureArguments_satisfiesH_iff_hgt` for
  `h = hgt(P)`): (H) holds exactly when `H_d` does for `d = h(2|pos|(2h + 1) + 1)`. Under (H)
  for `P`, (H) holds for `P'`, which lies in row 2, so `P'` satisfies `H_{2|P'|}`, and `P` then
  satisfies `H_d`.

The paper takes letters only for the factors of the arguments, and new symbols for the other
factors and rests; here every pure term has its letter and every term `g` its symbol `c_g`, and
one symbol `z` takes the place of the new symbols, as no two rests need different values. The
decision of whether a programme lies in row 5, and of (H) in it, is in
`Width/PureArgumentsDecision.lean`; the cost of the row is not formalised.

Uses, from the core: `Term.subst`, `Term.rename`, `Term.subst_rename`, `Term.subst_comp`,
`Term.Absent`, `Literal.Complementary`, `Interaction.literal`, `Interaction.argument`,
`Interaction.mem_equations`, `Interaction.mem_equations_of_mem_links`,
`ResourceOverlay.nodes` and `ProtectedFork.height`. From this package: `Width/PureTerms.lean`
(`PureTerm`, `PureTerm.word`, `PureTerm.tailOf` and their lemmas), `Width/LinearArguments.lean`
(`UnaryChain`, `UnarySymbols`, `unarySymbols_satisfiesH_iff`), `Width/Matchings.lean`
(`IsMatching`, `complementary_iff_solvable`, `HeightsAtMost`, `hgt`, `height_le_hgt`,
`SatisfiesH`, `SatisfiesHeight`), `Width/RouteFlows.lean` (`literalAt`, `argAt`, `PositionOn`,
`literal_eq_literalAt`, `exists_of_literal_eq_some`), `Width/ShiftGradedClauses.lean`
(`mem_of_literalAt`), `Width/CycleRankOne.lean` (`positionsOnR`, `mem_positionsOnR`,
`argAt_of_literalAt`, `sizeOnR`, `positionCount`), `Width/HeightDecision.lean`
(`subst_of_ground`) and `Width/GradedUnifiers.lean` (`absent_subst_symbol`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork ResourceOverlay FiniteUnification

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Pure and ground arguments -/

section Arguments

/-- **A pure term** (Paper IV, Section 7.7, before Table 5): a term whose leaves are all one
variable `y`, that is `φ[y/y]` for a pure term `φ`; a variable is pure. -/
def IsPure (t : Term Symbol) : Prop :=
  ∃ (φ : PureTerm) (y : Nat), t = φ.subst (.var y)

/-- A term is **ground or pure**, as the arguments on `R` of row 5 are. -/
def GroundOrPure (t : Term Symbol) : Prop :=
  (∀ y, Term.Absent y t) ∨ IsPure t

/-- **Row 5 of Table 5** ("pure", Theorem 7.12, RES-082): every argument on `R` is ground or
pure. -/
def PureArguments (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∀ (i : ι) (a : Literal Symbol), Item.literal a ∈ P i → R a.symbol → GroundOrPure a.arg

/-- `y` is a variable of `φ[y/y]`: a pure term is not ground. -/
theorem not_absent_subst_var (φ : PureTerm) (y : Nat) :
    ¬ Term.Absent y (φ.subst (.var y : Term Symbol)) :=
  fun h => PureTerm.absent_of_absent_subst h rfl

/-- **A pure term has one pure shape and one variable**: `φ[y/y] = φ'[y'/y']` only for `φ = φ'`
and `y = y'`. -/
theorem eq_of_subst_var_eq {φ φ' : PureTerm} {y y' : Nat}
    (h : φ.subst (.var y : Term Symbol) = φ'.subst (.var y')) : φ = φ' ∧ y = y' := by
  have hy : y = y' := Classical.byContradiction fun hne =>
    not_absent_subst_var φ' y' (h ▸ PureTerm.absent_subst (g := (.var y : Term Symbol)) hne φ)
  subst hy
  exact ⟨PureTerm.subst_injective _ h, rfl⟩

end Arguments

/-! ## Words in letters -/

section Letters

/-- **The symbols of the letter programme** (Paper IV, Appendix A.6, the proof of row 5): those of
`P`, under `Sum.inl`, a letter `a_φ` for each pure term `φ`, and a symbol `c_g` for each term
`g`. -/
abbrev LetterSymbol (Symbol : Type v) : Type v := Symbol ⊕ (PureTerm ⊕ Term Symbol)

/-- **The letter `a_φ`** of a pure term `φ`. -/
def letter (φ : PureTerm) : LetterSymbol Symbol := .inr (.inl φ)

/-- **The symbol `c_g`** of a term `g`, for the tails. -/
def tailSymbol (g : Term Symbol) : LetterSymbol Symbol := .inr (.inr g)

/-- **A word in letters**, `a_{φ₁}(a_{φ₂}(⋯ a_{φₙ}(x)))`, where `a(t)` is the pair `(a, t)`. -/
def spell : List PureTerm → Term (LetterSymbol Symbol) → Term (LetterSymbol Symbol)
  | [], x => x
  | φ :: w, x => .pair (.symbol (letter φ)) (spell w x)

/-- No letter: the term itself. -/
@[simp] theorem spell_nil (x : Term (LetterSymbol Symbol)) : spell [] x = x := rfl

/-- One more letter in front. -/
@[simp] theorem spell_cons (φ : PureTerm) (w : List PureTerm) (x : Term (LetterSymbol Symbol)) :
    spell (φ :: w) x = .pair (.symbol (letter φ)) (spell w x) := rfl

/-- Two words in a row spell their concatenation. -/
theorem spell_append (w' : List PureTerm) (x : Term (LetterSymbol Symbol)) :
    ∀ w : List PureTerm, spell (w ++ w') x = spell w (spell w' x)
  | [] => rfl
  | φ :: w => by rw [List.cons_append, spell_cons, spell_cons, spell_append w' x w]

/-- A substitution goes past the letters. -/
theorem subst_spell (ρ : Nat → Term (LetterSymbol Symbol)) (x : Term (LetterSymbol Symbol)) :
    ∀ w : List PureTerm, Term.subst ρ (spell w x) = spell w (Term.subst ρ x)
  | [] => rfl
  | φ :: w => by rw [spell_cons, spell_cons, Term.subst_pair, Term.subst_symbol, subst_spell ρ x w]

/-- Letters add no variable. -/
theorem absent_spell {x : Term (LetterSymbol Symbol)} {y : Nat} (h : Term.Absent y x) :
    ∀ w : List PureTerm, Term.Absent y (spell w x)
  | [] => h
  | _ :: w => ⟨trivial, absent_spell h w⟩

/-- **Letters applied to a variable form a unary chain.** -/
theorem unaryChain_spell (y : Nat) :
    ∀ w : List PureTerm, UnaryChain (spell w (.var y : Term (LetterSymbol Symbol)))
  | [] => .var y
  | φ :: w => .cons (letter φ) (unaryChain_spell y w)

/-- Each letter adds two nodes, its symbol and its pair. -/
theorem nodes_spell (x : Term (LetterSymbol Symbol)) :
    ∀ w : List PureTerm, nodes (spell w x) = 2 * w.length + nodes x
  | [] => by simp
  | φ :: w => by
    rw [spell_cons, List.length_cons]
    change 1 + 1 + nodes (spell w x) = _
    rw [nodes_spell x w]
    omega

open Classical in
/-- **The letter form of a term** (Paper IV, Appendix A.6, the proof of row 5): a ground term
`φ₁ ⋯ φₙ[g₀/y]`, with its tail `g₀` and irreducible `φᵢ`, becomes `a_{φ₁}(⋯ a_{φₙ}(c_{g₀}))`,
and a pure term `φ₁ ⋯ φₙ` in the variable `y` becomes `a_{φ₁}(⋯ a_{φₙ}(y))`. Any other term `t`
becomes `c_t`; the proof does not use it. -/
noncomputable def toLetters (t : Term Symbol) : Term (LetterSymbol Symbol) :=
  if ∀ x, Term.Absent x t then
    spell (PureTerm.word (PureTerm.tailOf t).1) (.symbol (tailSymbol (PureTerm.tailOf t).2))
  else if h : IsPure t then spell (PureTerm.word h.choose) (.var h.choose_spec.choose)
  else .symbol (tailSymbol t)

/-- The letter form of a ground term: its factors, then its tail. -/
theorem toLetters_of_ground {g : Term Symbol} (hg : ∀ x, Term.Absent x g) :
    toLetters g =
      spell (PureTerm.word (PureTerm.tailOf g).1) (.symbol (tailSymbol (PureTerm.tailOf g).2)) := by
  unfold toLetters
  split
  · rfl
  · next h => exact absurd hg h

/-- **The letter form of a pure term** `φ` in `y`: the factors of `φ`, then `y`. -/
theorem toLetters_pure (φ : PureTerm) (y : Nat) :
    toLetters (φ.subst (.var y : Term Symbol)) = spell (PureTerm.word φ) (.var y) := by
  unfold toLetters
  split
  · next hg => exact absurd (hg y) (not_absent_subst_var φ y)
  · split
    · next hp =>
      obtain ⟨h₁, h₂⟩ := eq_of_subst_var_eq hp.choose_spec.choose_spec
      rw [← h₂, ← h₁]
    · next hp => exact absurd ⟨φ, y, rfl⟩ hp

/-- **The letter form of `φ[g/y]`**, for a ground `g`: the factors of `φ`, then the letter form
of `g`, by the uniqueness of the factors and of the tail. -/
theorem toLetters_subst_of_ground {g : Term Symbol} (hg : ∀ x, Term.Absent x g) (φ : PureTerm) :
    toLetters (φ.subst g) = spell (PureTerm.word φ) (toLetters g) := by
  have hφg : ∀ x, Term.Absent x (φ.subst g) := fun x => PureTerm.absent_subst (hg x) φ
  rw [toLetters_of_ground hφg, toLetters_of_ground hg, PureTerm.tailOf_subst hg]
  dsimp only
  rw [PureTerm.word_mul, spell_append]

/-- **Writing values in letters commutes with substitution** on a ground or pure term, for a
ground substitution. -/
theorem subst_toLetters {u : Term Symbol} (hu : GroundOrPure u) {σ : Nat → Term Symbol}
    (hσ : ∀ x y, Term.Absent y (σ x)) :
    Term.subst (fun x => toLetters (σ x)) (toLetters u) = toLetters (Term.subst σ u) := by
  rcases hu with hg | ⟨φ, y, rfl⟩
  · rw [subst_of_ground hg, toLetters_of_ground hg, subst_spell, Term.subst_symbol]
  · rw [toLetters_pure, subst_spell, PureTerm.subst_subst, Term.subst_var, Term.subst_var,
      toLetters_subst_of_ground (hσ y)]

/-- **Writing values in letters**, on a renamed ground or pure term. -/
theorem toLetters_subst_rename {u : Term Symbol} (hu : GroundOrPure u) {σ : Nat → Term Symbol}
    (hσ : ∀ x y, Term.Absent y (σ x)) (f : Nat → Nat) :
    Term.subst (fun x => toLetters (σ x)) ((toLetters u).rename f) =
      toLetters (Term.subst σ (u.rename f)) := by
  rw [Term.subst_rename, Term.subst_rename]
  exact subst_toLetters hu fun x => hσ (f x)

open Classical in
/-- **Reading a term in letters back** (Paper IV, Appendix A.6, the proof of row 5), for the
arguments of height at most `H`: `a_φ(t)`, for a letter of height at most `H`, becomes `φ`
applied to the reading of `t`, and `c_g`, for a ground `g` of height at most `H`, becomes `g`.
Every other term, the rest of a word, becomes the symbol `z`, so the reading is ground. -/
noncomputable def fromLetters (H : Nat) (z : Symbol) : Term (LetterSymbol Symbol) → Term Symbol
  | .symbol (.inr (.inr g)) => if (∀ x, Term.Absent x g) ∧ height g ≤ H then g else .symbol z
  | .pair (.symbol (.inr (.inl φ))) t =>
    if φ.height ≤ H then φ.subst (fromLetters H z t) else .symbol z
  | _ => .symbol z

/-- A letter `a_φ` of height at most `H` is read as `φ`. -/
theorem fromLetters_letter {H : Nat} (z : Symbol) {φ : PureTerm} (hφ : φ.height ≤ H)
    (t : Term (LetterSymbol Symbol)) :
    fromLetters H z (.pair (.symbol (letter φ)) t) = φ.subst (fromLetters H z t) := by
  simp only [letter, fromLetters]
  split
  · rfl
  · next h => exact absurd hφ h

/-- `c_g`, for a ground `g` of height at most `H`, is read as `g`. -/
theorem fromLetters_tailSymbol {H : Nat} (z : Symbol) {g : Term Symbol}
    (hg : ∀ x, Term.Absent x g) (hH : height g ≤ H) :
    fromLetters H z (.symbol (tailSymbol g)) = g := by
  simp only [tailSymbol, fromLetters]
  split
  · rfl
  · next h => exact absurd ⟨hg, hH⟩ h

/-- A word of letters of height at most `H` is read as the product of its pure terms. -/
theorem fromLetters_spell {H : Nat} (z : Symbol) (x : Term (LetterSymbol Symbol)) :
    ∀ {w : List PureTerm}, (∀ φ ∈ w, φ.height ≤ H) →
      fromLetters H z (spell w x) = (PureTerm.prod w).subst (fromLetters H z x)
  | [], _ => rfl
  | φ :: w, hw => by
    rw [spell_cons, fromLetters_letter z (hw φ List.mem_cons_self),
      fromLetters_spell z x fun ψ hψ => hw ψ (List.mem_cons_of_mem φ hψ), PureTerm.prod_cons,
      PureTerm.subst_mul]

/-- **The reading is ground.** -/
theorem absent_fromLetters (H : Nat) (z : Symbol) (x : Nat) :
    ∀ v : Term (LetterSymbol Symbol), Term.Absent x (fromLetters H z v)
  | .var _ => trivial
  | .symbol (.inl _) => trivial
  | .symbol (.inr (.inl _)) => trivial
  | .symbol (.inr (.inr g)) => by
    simp only [fromLetters]
    split
    · next h => exact h.1 x
    · trivial
  | .pair (.var _) _ => trivial
  | .pair (.symbol (.inl _)) _ => trivial
  | .pair (.symbol (.inr (.inr _))) _ => trivial
  | .pair (.symbol (.inr (.inl φ))) t => by
    simp only [fromLetters]
    split
    · exact PureTerm.absent_subst (absent_fromLetters H z x t) φ
    · trivial
  | .pair (.pair _ _) _ => trivial

/-- **The reading has height at most `H d + H`** for a term of height `d`: it is a product of at
most `d` pure terms of height at most `H`, applied to a ground term of height at most `H` or to
`z`. -/
theorem height_fromLetters_le (H : Nat) (z : Symbol) :
    ∀ v : Term (LetterSymbol Symbol), height (fromLetters H z v) ≤ H * height v + H
  | .var _ => Nat.zero_le _
  | .symbol (.inl _) => Nat.zero_le _
  | .symbol (.inr (.inl _)) => Nat.zero_le _
  | .symbol (.inr (.inr g)) => by
    simp only [fromLetters]
    split
    · next h => exact h.2.trans (Nat.le_add_left _ _)
    · exact Nat.zero_le _
  | .pair (.var _) _ => Nat.zero_le _
  | .pair (.symbol (.inl _)) _ => Nat.zero_le _
  | .pair (.symbol (.inr (.inr _))) _ => Nat.zero_le _
  | .pair (.symbol (.inr (.inl φ))) t => by
    simp only [fromLetters]
    split
    · next h =>
      have ih := height_fromLetters_le H z t
      have hv : height (Term.pair (Term.symbol (Sum.inr (Sum.inl φ) : LetterSymbol Symbol)) t) =
          1 + height t := by
        change 1 + max 0 (height t) = _
        rw [Nat.zero_max]
      rw [PureTerm.height_subst, hv, Nat.mul_add, Nat.mul_one]
      omega
    · exact Nat.zero_le _
  | .pair (.pair _ _) _ => Nat.zero_le _

/-- **Reading values back commutes with substitution** on a ground or pure term of height at most
`H`, for any substitution. -/
theorem fromLetters_subst_toLetters {H : Nat} (z : Symbol) {u : Term Symbol} (hu : GroundOrPure u)
    (huH : height u ≤ H) (ρ : Nat → Term (LetterSymbol Symbol)) :
    fromLetters H z (Term.subst ρ (toLetters u)) =
      Term.subst (fun x => fromLetters H z (ρ x)) u := by
  rcases hu with hg | ⟨φ, y, rfl⟩
  · obtain ⟨h₀, h₁⟩ := PureTerm.tailOf_spec hg
    have hh : (PureTerm.tailOf u).1.height + height (PureTerm.tailOf u).2 ≤ H := by
      rw [← PureTerm.height_subst, ← h₁]
      exact huH
    rw [toLetters_of_ground hg, subst_spell, Term.subst_symbol,
      fromLetters_spell z _ fun ψ hψ => (PureTerm.height_le_of_mem_word hψ).trans (by omega),
      PureTerm.prod_word, fromLetters_tailSymbol z h₀.1 (by omega), ← h₁, subst_of_ground hg]
  · have hφ : φ.height ≤ H := by
      have h := PureTerm.height_subst (.var y : Term Symbol) φ
      change _ = φ.height + 0 at h
      omega
    rw [toLetters_pure, subst_spell, Term.subst_var,
      fromLetters_spell z _ fun ψ hψ => (PureTerm.height_le_of_mem_word hψ).trans hφ,
      PureTerm.prod_word, PureTerm.subst_subst, Term.subst_var]

/-- **Reading values back**, on a renamed ground or pure term of height at most `H`. -/
theorem fromLetters_subst_rename {H : Nat} (z : Symbol) {u : Term Symbol} (hu : GroundOrPure u)
    (huH : height u ≤ H) (τ : Nat → Term (LetterSymbol Symbol)) (f : Nat → Nat) :
    fromLetters H z (Term.subst τ ((toLetters u).rename f)) =
      Term.subst (fun x => fromLetters H z (τ x)) (u.rename f) := by
  rw [Term.subst_rename, Term.subst_rename]
  exact fromLetters_subst_toLetters z hu huH fun x => τ (f x)

/-- **A ground or pure term of height at most `H` has at most `2H + 1` nodes in letters**: at most
`H` letters, as each irreducible factor has a height of at least `1`, and a last leaf. -/
theorem nodes_toLetters_le {u : Term Symbol} (hu : GroundOrPure u) {H : Nat}
    (huH : height u ≤ H) : nodes (toLetters u) ≤ 2 * H + 1 := by
  rcases hu with hg | ⟨φ, y, rfl⟩
  · obtain ⟨-, h₁⟩ := PureTerm.tailOf_spec hg
    have hh : (PureTerm.tailOf u).1.height + height (PureTerm.tailOf u).2 ≤ H := by
      rw [← PureTerm.height_subst, ← h₁]
      exact huH
    have hw := PureTerm.length_word_le (PureTerm.tailOf u).1
    rw [toLetters_of_ground hg, nodes_spell]
    change 2 * _ + 1 ≤ _
    omega
  · have hφ : φ.height ≤ H := by
      have h := PureTerm.height_subst (.var y : Term Symbol) φ
      change _ = φ.height + 0 at h
      omega
    have hw := PureTerm.length_word_le φ
    rw [toLetters_pure, nodes_spell]
    change 2 * _ + 1 ≤ _
    omega

end Letters

/-! ## The letter programme -/

section Programme

/-- **A literal in letters**: its sign, its symbol under `Sum.inl`, and its argument in letters. -/
noncomputable def letterLiteral (a : Literal Symbol) : Literal (LetterSymbol Symbol) :=
  ⟨a.sign, .inl a.symbol, toLetters a.arg⟩

/-- **An item in letters.** -/
noncomputable def letterItem : Item Symbol → Item (LetterSymbol Symbol)
  | .term t => .term (toLetters t)
  | .literal a => .literal (letterLiteral a)

/-- **The letter programme** `P'` (Paper IV, Appendix A.6, the proof of row 5): it has the indices
and positions of `P`, with every argument in letters. -/
noncomputable def letterProgramme (P : ι → Clause Symbol) : ι → Clause (LetterSymbol Symbol) :=
  fun i => (P i).map letterItem

/-- **`R` in letters**: the symbols of `R`, under `Sum.inl`. -/
def letterR (R : Symbol → Prop) : LetterSymbol Symbol → Prop
  | .inl a => R a
  | .inr _ => False

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- The letter programme has the literals of `P` at the same positions, in letters. -/
theorem literalAt_letterProgramme (P : ι → Clause Symbol) (i : ι) (k : Nat) :
    literalAt (letterProgramme P) i k = (literalAt P i k).map letterLiteral := by
  unfold literalAt letterProgramme
  rw [List.getElem?_map]
  cases (P i)[k]? with
  | none => rfl
  | some it => cases it <;> rfl

/-- At each occurrence of an interaction, the literal of the letter programme is that of `P`, in
letters. -/
theorem literal_letterProgramme (P : ι → Clause Symbol) (Γ : TranscendentalSyntax.Interaction ι)
    (o : Occurrence) : Γ.literal (letterProgramme P) o = (Γ.literal P o).map letterLiteral := by
  cases h : Γ.instances[o.inst]? with
  | none => simp [Interaction.literal, Interaction.item, h]
  | some i => rw [literal_eq_literalAt h, literal_eq_literalAt h, literalAt_letterProgramme]

/-- At each occurrence of an interaction, the argument of the letter programme, renamed by its
instance, is that of `P` in letters, renamed. -/
theorem argument_letterProgramme (P : ι → Clause Symbol) (Γ : TranscendentalSyntax.Interaction ι)
    (o : Occurrence) :
    Γ.argument (letterProgramme P) o =
      (Γ.literal P o).map fun a => (toLetters a.arg).rename (slot o.inst) := by
  rw [Interaction.argument, literal_letterProgramme, Option.map_map]
  rfl

/-- **The positions on `R` are those of `P`.** -/
theorem positionOn_letterProgramme_iff {i : ι} {k : Nat} :
    PositionOn (letterProgramme P) (letterR R) i k ↔ PositionOn P R i k := by
  unfold PositionOn
  rw [literalAt_letterProgramme]
  constructor
  · rintro ⟨a', ha', hR⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ha'
    exact ⟨a, ha, hR⟩
  · rintro ⟨a, ha, hR⟩
    exact ⟨letterLiteral a, by rw [ha]; rfl, hR⟩

/-- The positions on `R` of each index are those of `P`. -/
theorem positionsOnR_letterProgramme (j : ι) :
    positionsOnR (letterProgramme P) (letterR R) j = positionsOnR P R j :=
  Finset.ext fun _ => by rw [mem_positionsOnR, mem_positionsOnR, positionOn_letterProgramme_iff]

/-- **`|pos|` is that of `P`.** -/
theorem positionCount_letterProgramme [Fintype ι] :
    positionCount (letterProgramme P) (letterR R) = positionCount P R := by
  unfold positionCount
  simp only [positionsOnR_letterProgramme]

/-- **`|P'| ≤ |pos|(2h + 1)`** (Paper IV, Appendix A.6, the proof of row 5): every argument on `R`
of the letter programme has at most `2h + 1` nodes. -/
theorem sizeOnR_letterProgramme_le [Fintype ι] (hP : PureArguments P R) {H : Nat}
    (hH : HeightsAtMost P R H) :
    sizeOnR (letterProgramme P) (letterR R) ≤ positionCount P R * (2 * H + 1) := by
  unfold sizeOnR positionCount
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [positionsOnR_letterProgramme, Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨a, ha, hR⟩ := mem_positionsOnR.mp hp
  have ha' : literalAt (letterProgramme P) j p = some (letterLiteral a) := by
    rw [literalAt_letterProgramme, ha]
    rfl
  rw [argAt_of_literalAt ha', Nat.one_mul]
  exact nodes_toLetters_le (hP j a (mem_of_literalAt ha) hR) (hH j a (mem_of_literalAt ha) hR)

/-- **The letter programme lies in row 2** (Paper IV, Appendix A.6, the proof of row 5): each
argument on `R` is ground or `a_{φ₁}(⋯ a_{φₙ}(y))`. -/
theorem unarySymbols_letterProgramme (hP : PureArguments P R) :
    UnarySymbols (letterProgramme P) (letterR R) := by
  intro i a' ha' hR
  obtain ⟨it, hit, he⟩ := List.mem_map.mp ha'
  cases it with
  | term t => cases he
  | literal a =>
    cases he
    rcases hP i a hit hR with hg | ⟨φ, y, hy⟩
    · left
      intro x
      show Term.Absent x (toLetters a.arg)
      rw [toLetters_of_ground hg]
      exact absent_spell (by trivial) _
    · right
      show UnaryChain (toLetters a.arg)
      rw [hy, toLetters_pure]
      exact unaryChain_spell y _

/-- A unifier made ground: every variable sent to `z` afterwards. -/
theorem solves_ground (z : Symbol) {eqs : List (Equation Symbol)} {ρ : Nat → Term Symbol}
    (h : Solves eqs ρ) : Solves eqs fun x => Term.subst (fun _ => .symbol z) (ρ x) :=
  fun e he => by rw [← Term.subst_comp, ← Term.subst_comp, h e he]

/-- **Partners in `P` are partners in letters.** -/
theorem complementary_letterLiteral (z : Symbol) {a b : Literal Symbol} (ha : GroundOrPure a.arg)
    (hb : GroundOrPure b.arg) (h : a.Complementary b) :
    (letterLiteral a).Complementary (letterLiteral b) := by
  obtain ⟨hs, hf, ρ, hρ⟩ := (complementary_iff_solvable a b).mp h
  have hσ := solves_ground z hρ
  have hg : ∀ x y, Term.Absent y (Term.subst (fun _ => .symbol z) (ρ x)) :=
    fun x y => GradedFlows.absent_subst_symbol z y (ρ x)
  refine (complementary_iff_solvable _ _).mpr ⟨hs, congrArg Sum.inl hf,
    fun x => toLetters (Term.subst (fun _ => .symbol z) (ρ x)), fun e he => ?_⟩
  rw [List.mem_singleton] at he
  subst he
  have h₁ : Term.subst (fun x => Term.subst (fun _ => .symbol z) (ρ x)) (a.arg.rename (slot 0)) =
      Term.subst (fun x => Term.subst (fun _ => .symbol z) (ρ x)) (b.arg.rename (slot 1)) :=
    hσ _ (List.mem_singleton_self _)
  show Term.subst _ ((toLetters a.arg).rename (slot 0)) =
    Term.subst _ ((toLetters b.arg).rename (slot 1))
  rw [toLetters_subst_rename ha hg, toLetters_subst_rename hb hg, h₁]

/-- **Partners in letters are partners in `P`.** -/
theorem complementary_of_letterLiteral (z : Symbol) {a b : Literal Symbol}
    (ha : GroundOrPure a.arg) (hb : GroundOrPure b.arg)
    (h : (letterLiteral a).Complementary (letterLiteral b)) : a.Complementary b := by
  obtain ⟨hs, hf, τ, hτ⟩ := (complementary_iff_solvable _ _).mp h
  have h₁ : Term.subst τ ((toLetters a.arg).rename (slot 0)) =
      Term.subst τ ((toLetters b.arg).rename (slot 1)) :=
    hτ _ (List.mem_singleton_self _)
  refine (complementary_iff_solvable a b).mpr ⟨hs, Sum.inl.inj hf,
    fun x => fromLetters (max (height a.arg) (height b.arg)) z (τ x), fun e he => ?_⟩
  rw [List.mem_singleton] at he
  subst he
  show Term.subst _ (a.arg.rename (slot 0)) = Term.subst _ (b.arg.rename (slot 1))
  rw [← fromLetters_subst_rename z ha (Nat.le_max_left _ _) τ (slot 0),
    ← fromLetters_subst_rename z hb (Nat.le_max_right _ _) τ (slot 1), h₁]

/-- **The two programmes have the same partners** (Paper IV, Appendix A.6, the proof of row 5). -/
theorem complementary_letterLiteral_iff (z : Symbol) {a b : Literal Symbol}
    (ha : GroundOrPure a.arg) (hb : GroundOrPure b.arg) :
    (letterLiteral a).Complementary (letterLiteral b) ↔ a.Complementary b :=
  ⟨complementary_of_letterLiteral z ha hb, complementary_letterLiteral z ha hb⟩

/-- The literal on `R` at an occurrence of an interaction of a programme of row 5 has a ground or
pure argument. -/
theorem groundOrPure_of_literal (hP : PureArguments P R) {Γ : TranscendentalSyntax.Interaction ι}
    {o : Occurrence} {a : Literal Symbol} (ho : Γ.literal P o = some a) (hR : R a.symbol) :
    GroundOrPure a.arg := by
  obtain ⟨i, -, hi⟩ := exists_of_literal_eq_some ho
  exact hP i a (mem_of_literalAt hi) hR

/-- The literal on `R` at an occurrence of an interaction has an argument of height at most `H`,
for each bound `H` of the heights of the arguments on `R`. -/
theorem height_le_of_literal {H : Nat} (hH : HeightsAtMost P R H)
    {Γ : TranscendentalSyntax.Interaction ι} {o : Occurrence} {a : Literal Symbol}
    (ho : Γ.literal P o = some a) (hR : R a.symbol) : height a.arg ≤ H := by
  obtain ⟨i, -, hi⟩ := exists_of_literal_eq_some ho
  exact hH i a (mem_of_literalAt hi) hR

/-- Partners have one symbol, so both are on `R` when one is. -/
theorem mem_of_complementary {a b : Literal Symbol} (h : a.Complementary b) (hR : R a.symbol) :
    R b.symbol :=
  h.2.1 ▸ hR

/-- **The two programmes have the same matchings** (Paper IV, Appendix A.6, the proof of row 5):
the same instances, with links that join partners in one exactly when they do in the other. -/
theorem isMatching_letterProgramme_iff (z : Symbol) (hP : PureArguments P R)
    {Γ : TranscendentalSyntax.Interaction ι} :
    IsMatching (letterProgramme P) (letterR R) Γ ↔ IsMatching P R Γ := by
  constructor
  · intro h
    refine ⟨fun l hl => ?_, h.disjoint⟩
    obtain ⟨a', b', ha', hb', hR, hab⟩ := h.partners l hl
    rw [literal_letterProgramme] at ha' hb'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ha'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    have hR' : R a.symbol := hR
    have hRb : R b.symbol := (Sum.inl.inj hab.2.1 : a.symbol = b.symbol) ▸ hR'
    exact ⟨a, b, ha, hb, hR', complementary_of_letterLiteral z (groundOrPure_of_literal hP ha hR')
      (groundOrPure_of_literal hP hb hRb) hab⟩
  · intro h
    refine ⟨fun l hl => ?_, h.disjoint⟩
    obtain ⟨a, b, ha, hb, hR, hab⟩ := h.partners l hl
    refine ⟨letterLiteral a, letterLiteral b, by rw [literal_letterProgramme, ha]; rfl,
      by rw [literal_letterProgramme, hb]; rfl, hR, ?_⟩
    exact complementary_letterLiteral z (groundOrPure_of_literal hP ha hR)
      (groundOrPure_of_literal hP hb (mem_of_complementary hab hR)) hab

/-- **The equations of a matching**: each joins the arguments, renamed by their instances, of
the two literals on `R` at the ends of a link. -/
theorem exists_link_of_mem_equations {Q : ι → Clause Symbol}
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching Q R Γ) {e : Equation Symbol}
    (he : e ∈ Γ.equations Q) :
    ∃ l ∈ Γ.links, ∃ a b, Γ.literal Q l.1 = some a ∧ Γ.literal Q l.2 = some b ∧ R a.symbol ∧
      R b.symbol ∧ e = (a.arg.rename (slot l.1.inst), b.arg.rename (slot l.2.inst)) := by
  obtain ⟨l, hl, h₁, h₂⟩ := Interaction.mem_equations.mp he
  obtain ⟨a, b, ha, hb, hR, hab⟩ := hΓ.partners l hl
  rw [Interaction.argument, ha] at h₁
  rw [Interaction.argument, hb] at h₂
  refine ⟨l, hl, a, b, ha, hb, hR, mem_of_complementary hab hR, ?_⟩
  exact Prod.ext (Option.some.inj h₁).symm (Option.some.inj h₂).symm

/-- **A solution in `P` gives one in letters**: a ground unifier of the equations of a matching
of `P`, written in letters, solves those of the letter programme. -/
theorem solvable_letterProgramme (z : Symbol) (hP : PureArguments P R)
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) (h : Γ.Solvable P) :
    Γ.Solvable (letterProgramme P) := by
  obtain ⟨ρ, hρ⟩ := h
  have hσ := solves_ground z hρ
  have hg : ∀ x y, Term.Absent y (Term.subst (fun _ => .symbol z) (ρ x)) :=
    fun x y => GradedFlows.absent_subst_symbol z y (ρ x)
  refine ⟨fun x => toLetters (Term.subst (fun _ => .symbol z) (ρ x)), fun e he => ?_⟩
  have hΓ' := (isMatching_letterProgramme_iff z hP).mpr hΓ
  obtain ⟨l, hl, a', b', ha', hb', hR, hRb, rfl⟩ := exists_link_of_mem_equations hΓ' he
  rw [literal_letterProgramme] at ha' hb'
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ha'
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
  have he' : (a.arg.rename (slot l.1.inst), b.arg.rename (slot l.2.inst)) ∈ Γ.equations P :=
    Interaction.mem_equations_of_mem_links hl (by rw [Interaction.argument, ha]; rfl)
      (by rw [Interaction.argument, hb]; rfl)
  show Term.subst _ ((toLetters a.arg).rename (slot l.1.inst)) =
    Term.subst _ ((toLetters b.arg).rename (slot l.2.inst))
  rw [toLetters_subst_rename (groundOrPure_of_literal hP ha hR) hg,
    toLetters_subst_rename (groundOrPure_of_literal hP hb hRb) hg, hσ _ he']

/-- **A solution in letters gives one in `P`**: a unifier of the equations of a matching of the
letter programme, read back, solves those of `P`. -/
theorem solves_fromLetters (z : Symbol) (hP : PureArguments P R) {H : Nat}
    (hH : HeightsAtMost P R H) {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ)
    {τ : Nat → Term (LetterSymbol Symbol)} (hτ : Solves (Γ.equations (letterProgramme P)) τ) :
    Solves (Γ.equations P) fun x => fromLetters H z (τ x) := by
  intro e he
  obtain ⟨l, hl, a, b, ha, hb, hR, hRb, rfl⟩ := exists_link_of_mem_equations hΓ he
  have he' : ((toLetters a.arg).rename (slot l.1.inst), (toLetters b.arg).rename (slot l.2.inst)) ∈
      Γ.equations (letterProgramme P) :=
    Interaction.mem_equations_of_mem_links hl (by rw [argument_letterProgramme, ha]; rfl)
      (by rw [argument_letterProgramme, hb]; rfl)
  show Term.subst _ (a.arg.rename (slot l.1.inst)) = Term.subst _ (b.arg.rename (slot l.2.inst))
  rw [← fromLetters_subst_rename z (groundOrPure_of_literal hP ha hR)
      (height_le_of_literal hH ha hR),
    ← fromLetters_subst_rename z (groundOrPure_of_literal hP hb hRb)
      (height_le_of_literal hH hb hRb), hτ _ he']

/-- **The two programmes have the same solvable matchings** (Paper IV, Appendix A.6, the proof of
row 5). -/
theorem solvable_letterProgramme_iff (z : Symbol) (hP : PureArguments P R) {H : Nat}
    (hH : HeightsAtMost P R H) {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) :
    Γ.Solvable (letterProgramme P) ↔ Γ.Solvable P :=
  ⟨fun ⟨_, hτ⟩ => ⟨_, solves_fromLetters z hP hH hΓ hτ⟩, solvable_letterProgramme z hP hΓ⟩

/-- **(H) for `P` is (H) for the letter programme.** -/
theorem satisfiesH_letterProgramme_iff (z : Symbol) (hP : PureArguments P R) {H : Nat}
    (hH : HeightsAtMost P R H) :
    SatisfiesH (letterProgramme P) (letterR R) ↔ SatisfiesH P R := by
  constructor
  · intro h Γ hΓ
    exact (solvable_letterProgramme_iff z hP hH hΓ).mp
      (h Γ ((isMatching_letterProgramme_iff z hP).mpr hΓ))
  · intro h Γ hΓ
    have hΓ' := (isMatching_letterProgramme_iff z hP).mp hΓ
    exact solvable_letterProgramme z hP hΓ' (h Γ hΓ')

/-- **Heights come back multiplied by `H`** (Paper IV, Appendix A.6, the proof of row 5): if the
letter programme satisfies `H_d`, then `P` satisfies `H_{H d + H}`, for every bound `H` of the
heights of the arguments on `R` of `P`. -/
theorem SatisfiesHeight.of_letterProgramme (z : Symbol) (hP : PureArguments P R) {H : Nat}
    (hH : HeightsAtMost P R H) {d : Nat} (h : SatisfiesHeight (letterProgramme P) (letterR R) d) :
    SatisfiesHeight P R (H * d + H) := by
  intro Γ hΓ
  obtain ⟨τ, hτ, -, hτd⟩ := h Γ ((isMatching_letterProgramme_iff z hP).mpr hΓ)
  refine ⟨fun x => fromLetters H z (τ x), solves_fromLetters z hP hH hΓ hτ,
    fun x y => absent_fromLetters H z y (τ x), fun o a ho hR => ?_⟩
  have ho' : Γ.literal (letterProgramme P) o = some (letterLiteral a) := by
    rw [literal_letterProgramme, ho]
    rfl
  have h₁ : height (Term.subst τ ((toLetters a.arg).rename (slot o.inst))) ≤ d := hτd o _ ho' hR
  show height (Term.subst _ (a.arg.rename (slot o.inst))) ≤ _
  rw [← fromLetters_subst_rename z (groundOrPure_of_literal hP ho hR)
    (height_le_of_literal hH ho hR) τ (slot o.inst)]
  exact (height_fromLetters_le H z _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left H h₁) H)

end Programme

/-! ## Row 5 -/

section Row

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **Row 5 of Theorem 7.12** (RES-082; the proof of row 5 in Appendix A.6): a finite programme
whose arguments on `R` are all ground or pure, of heights at most `H`, satisfies (H) on `R`
exactly when it satisfies `H_d` for `d = H(2|pos|(2H + 1) + 1)`. The symbol `z` plays the paper's
`nil`, and takes the place of the new symbols of the paper. -/
theorem pureArguments_satisfiesH_iff [Fintype ι] (z : Symbol) (hP : PureArguments P R) {H : Nat}
    (hH : HeightsAtMost P R H) :
    SatisfiesH P R ↔ SatisfiesHeight P R (H * (2 * (positionCount P R * (2 * H + 1)) + 1)) := by
  refine ⟨fun h => ?_, SatisfiesHeight.satisfiesH⟩
  have h₁ := (unarySymbols_satisfiesH_iff (.inl z) (unarySymbols_letterProgramme hP)).mp
    ((satisfiesH_letterProgramme_iff z hP hH).mpr h)
  refine (h₁.of_letterProgramme z hP hH).mono ?_
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left H (Nat.mul_le_mul_left 2 (sizeOnR_letterProgramme_le hP hH))) H

/-- **Row 5 of Theorem 7.12** (RES-082), with `h = hgt(P)`: a finite programme whose arguments on
`R` are all ground or pure satisfies (H) on `R` exactly when it satisfies `H_d` for
`d = h(2|pos|(2h + 1) + 1)`, the `d` of row 5 of Table 5. -/
theorem pureArguments_satisfiesH_iff_hgt [Fintype ι] (z : Symbol) (hP : PureArguments P R) :
    SatisfiesH P R ↔
      SatisfiesHeight P R (hgt P R * (2 * (positionCount P R * (2 * hgt P R + 1)) + 1)) :=
  pureArguments_satisfiesH_iff z hP height_le_hgt

end Row

end Matchings
end Contraction
