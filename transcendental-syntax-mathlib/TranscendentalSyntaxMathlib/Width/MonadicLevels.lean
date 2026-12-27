import TranscendentalSyntax.Interactions.Renaming
import TranscendentalSyntaxMathlib.Width.OneVariableTerms

/-!
# Letters and levels

The levels of Paper IV (Resources), Appendix A.6, "Rows 7 and 8: marked contexts", proof of row 7
of Theorem 7.12, part *Levels of ground terms*, for a list `L` of letters given as an argument.

* **Letters** (`Letters`): one-variable terms other than `y`, no two different ones of which have
  a common value: `φ[g/y] ≠ φ'[g'/y]` for all terms `g` and `g'`.
* **Words and bases** (`Decomposes`, `wordOf`, `baseOf`, `levelOf`): every term `g` is, in one way
  only, `φ₁ ⋯ φₙ[g₀/y]` for letters `φᵢ` and a *base* `g₀` that is no letter applied to a term
  (`exists_decomposes`, `Decomposes.unique`); `n` is its *level*. Letters are removed from the top
  of `g`: two letters with a value in common are equal, and a one-variable term is injective.
* **Levels add** (`wordOf_subst_prod`, `baseOf_subst_prod`, `levelOf_subst_prod`): the word of
  `w[g/y]`, for a word `w` of letters, is `w` followed by the word of `g`, with the base of `g`.
* **Heights** (`height_le_levelOf`, `levelOf_le_height`, `levelOf_add_height_baseOf_le`): a term
  of level `n` and base `g₀` has height at most `n h_Φ + hgt(g₀)`, for `h_Φ` a bound on the
  heights of the letters; and the level of a term and the height of its base add up to at most
  its height.
* **Letters on ground terms** (`LettersGround`, `letters_iff_ground`): the paper asks
  `φ[g/y] ≠ φ'[g'/y]` for ground terms `g` and `g'` only; with a symbol at hand (the paper's
  `nil`), this is the same as asking it for all terms.
* **Factorisation over the letters** (`atVar`, `divLeft`, `wordIn`, `levelIn`): `wordIn` finds
  the word of letters whose product is a one-variable term, when there is one, by dividing on the
  left (`wordIn_eq_some`, `wordIn_prod`); the word is unique (`prod_injective`), and `levelIn` is
  its length.

The paper's letters are the irreducible factors of the terms of the free bindings; here the
letters are any list with the properties above, over which those terms factor.

Uses, from the core: `ProtectedFork.height`; `Term` with `pair`, `subst`, `subst_pair`, `symbol`,
`var` and `vars`. From this package: `Width/OneVariableTerms.lean` (`OneVarTerm` with `HasVar`,
`height`, `height_subst_prod_le`, `length_le_height_prod`, `lt_height_mul`, `lt_height_subst`,
`mul`, `pair`, `pair_mul`, `prod`, `prod_append`, `prod_cons`, `prod_nil`, `subst`,
`subst_injective`, `subst_mul`, `subst_pair`, `subst_var`, `symbol` and `var`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe v

namespace OneVarTerm

variable {Symbol : Type v}

/-! ## Letters -/

/-- **Letters** (Paper IV, Appendix A.6, row 7): one-variable terms other than `y`, no two
different ones of which have a common value. -/
structure Letters (L : List (OneVarTerm Symbol)) : Prop where
  /-- `y` occurs in each letter. -/
  hasVar : ∀ φ ∈ L, φ.HasVar
  /-- No letter is `y`. -/
  ne_var : ∀ φ ∈ L, φ ≠ .var
  /-- Two different letters have no common value. -/
  apart : ∀ φ ∈ L, ∀ φ' ∈ L, φ ≠ φ' → ∀ g g' : Term Symbol, φ.subst g ≠ φ'.subst g'

/-- **A base** for the letters `L`: a term that is no letter applied to a term. -/
def IsBase (L : List (OneVarTerm Symbol)) (g : Term Symbol) : Prop :=
  ∀ φ ∈ L, ∀ g' : Term Symbol, φ.subst g' ≠ g

/-- **A decomposition** of `g`: a word `w` of letters and a base `g₀` with `g = w[g₀/y]`. -/
structure Decomposes (L : List (OneVarTerm Symbol)) (g : Term Symbol)
    (w : List (OneVarTerm Symbol)) (g₀ : Term Symbol) : Prop where
  /-- The word is made of letters. -/
  over : ∀ φ ∈ w, φ ∈ L
  /-- The base is a base. -/
  base : IsBase L g₀
  /-- The word applied to the base is `g`. -/
  eq : (prod w).subst g₀ = g

variable {L : List (OneVarTerm Symbol)}

/-- **Every term has a decomposition**: remove letters from its top while one can; each removal
lowers the height. -/
theorem exists_decomposes (hL : Letters L) (g : Term Symbol) : ∃ w g₀, Decomposes L g w g₀ := by
  induction hn : ProtectedFork.height g using Nat.strongRecOn generalizing g with
  | _ n ih =>
    by_cases hb : IsBase L g
    · exact ⟨[], g, ⟨fun _ h => absurd h List.not_mem_nil, hb, rfl⟩⟩
    · have : ∃ φ ∈ L, ∃ g' : Term Symbol, φ.subst g' = g :=
        Classical.byContradiction fun hc => hb fun φ hφ g' e => hc ⟨φ, hφ, g', e⟩
      obtain ⟨φ, hφ, g', rfl⟩ := this
      have hlt := lt_height_subst g' (hL.hasVar φ hφ) (hL.ne_var φ hφ)
      obtain ⟨w, g₀, hd⟩ := ih _ (hn ▸ hlt) g' rfl
      refine ⟨φ :: w, g₀, ⟨fun ψ hψ => ?_, hd.base, ?_⟩⟩
      · rcases List.mem_cons.mp hψ with rfl | hψ
        · exact hφ
        · exact hd.over ψ hψ
      · rw [prod_cons, subst_mul, hd.eq]

/-- **The decomposition is unique**: two letters with a common value are equal, and a letter is
injective. -/
theorem Decomposes.unique (hL : Letters L) :
    ∀ {w w' : List (OneVarTerm Symbol)} {g g₀ g₀' : Term Symbol},
      Decomposes L g w g₀ → Decomposes L g w' g₀' → w = w' ∧ g₀ = g₀'
  | [], [], _, _, _, h, h' => by
    have e := h.eq
    have e' := h'.eq
    simp only [prod_nil, subst_var] at e e'
    exact ⟨rfl, e.trans e'.symm⟩
  | [], φ :: w', _, _, _, h, h' => by
    have e := h.eq
    have e' := h'.eq
    simp only [prod_nil, subst_var, prod_cons, subst_mul] at e e'
    exact absurd (e'.trans e.symm) (h.base φ (h'.over φ List.mem_cons_self) _)
  | φ :: w, [], _, _, _, h, h' => by
    have e := h.eq
    have e' := h'.eq
    simp only [prod_nil, subst_var, prod_cons, subst_mul] at e e'
    exact absurd (e.trans e'.symm) (h'.base φ (h.over φ List.mem_cons_self) _)
  | φ :: w, φ' :: w', _, _, _, h, h' => by
    have e := h.eq
    have e' := h'.eq
    simp only [prod_cons, subst_mul] at e e'
    have hφ := h.over φ List.mem_cons_self
    have hφ' := h'.over φ' List.mem_cons_self
    have hpp : φ = φ' :=
      Classical.byContradiction fun hne => hL.apart φ hφ φ' hφ' hne _ _ (e.trans e'.symm)
    subst hpp
    have hs := subst_injective (hL.hasVar φ hφ) (e.trans e'.symm)
    obtain ⟨hw, hg⟩ := Decomposes.unique hL
      (⟨fun ψ hψ => h.over ψ (List.mem_cons_of_mem φ hψ), h.base, rfl⟩ :
        Decomposes L ((prod w).subst _) w _)
      (⟨fun ψ hψ => h'.over ψ (List.mem_cons_of_mem φ hψ), h'.base, hs.symm⟩ :
        Decomposes L ((prod w).subst _) w' _)
    exact ⟨by rw [hw], hg⟩

open Classical in
/-- **The word of `g`**: the letters removed from its top, the first one outermost. -/
noncomputable def wordOf (L : List (OneVarTerm Symbol)) (g : Term Symbol) :
    List (OneVarTerm Symbol) :=
  if h : ∃ w g₀, Decomposes L g w g₀ then Classical.choose h else []

open Classical in
/-- **The base of `g`**: what is left of `g` when its word is removed. -/
noncomputable def baseOf (L : List (OneVarTerm Symbol)) (g : Term Symbol) : Term Symbol :=
  if h : ∃ w g₀, Decomposes L g w g₀ then Classical.choose (Classical.choose_spec h) else g

/-- **The level of `g`**: the length of its word. -/
noncomputable def levelOf (L : List (OneVarTerm Symbol)) (g : Term Symbol) : Nat :=
  (wordOf L g).length

/-- The word and the base of a term decompose it. -/
theorem decomposes_wordOf (hL : Letters L) (g : Term Symbol) :
    Decomposes L g (wordOf L g) (baseOf L g) := by
  have h := exists_decomposes hL g
  simp only [wordOf, baseOf, h, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- Every decomposition of `g` is its word and its base. -/
theorem Decomposes.eq_wordOf (hL : Letters L) {g g₀ : Term Symbol} {w : List (OneVarTerm Symbol)}
    (h : Decomposes L g w g₀) : w = wordOf L g ∧ g₀ = baseOf L g :=
  h.unique hL (decomposes_wordOf hL g)

/-- A term is its word applied to its base. -/
theorem subst_wordOf (hL : Letters L) (g : Term Symbol) :
    (prod (wordOf L g)).subst (baseOf L g) = g :=
  (decomposes_wordOf hL g).eq

/-- **Levels add**: the word of `w[g/y]`, for a word `w` of letters, is `w` followed by the word of
`g`. -/
theorem wordOf_subst_prod (hL : Letters L) {w : List (OneVarTerm Symbol)} (hw : ∀ φ ∈ w, φ ∈ L)
    (g : Term Symbol) : wordOf L ((prod w).subst g) = w ++ wordOf L g := by
  have hd : Decomposes L ((prod w).subst g) (w ++ wordOf L g) (baseOf L g) := by
    refine ⟨fun φ hφ => ?_, (decomposes_wordOf hL g).base, ?_⟩
    · rcases List.mem_append.mp hφ with hφ | hφ
      · exact hw φ hφ
      · exact (decomposes_wordOf hL g).over φ hφ
    · rw [prod_append, subst_mul, subst_wordOf hL]
  exact (hd.eq_wordOf hL).1.symm

/-- The base does not change along a word of letters. -/
theorem baseOf_subst_prod (hL : Letters L) {w : List (OneVarTerm Symbol)} (hw : ∀ φ ∈ w, φ ∈ L)
    (g : Term Symbol) : baseOf L ((prod w).subst g) = baseOf L g := by
  have hd : Decomposes L ((prod w).subst g) (w ++ wordOf L g) (baseOf L g) := by
    refine ⟨fun φ hφ => ?_, (decomposes_wordOf hL g).base, ?_⟩
    · rcases List.mem_append.mp hφ with hφ | hφ
      · exact hw φ hφ
      · exact (decomposes_wordOf hL g).over φ hφ
    · rw [prod_append, subst_mul, subst_wordOf hL]
  exact (hd.eq_wordOf hL).2.symm

/-- The level of `w[g/y]` is the length of `w` plus the level of `g`. -/
theorem levelOf_subst_prod (hL : Letters L) {w : List (OneVarTerm Symbol)} (hw : ∀ φ ∈ w, φ ∈ L)
    (g : Term Symbol) : levelOf L ((prod w).subst g) = w.length + levelOf L g := by
  rw [levelOf, wordOf_subst_prod hL hw, List.length_append, levelOf]

/-- The letters of a word are letters. -/
theorem mem_wordOf (hL : Letters L) {g : Term Symbol} {φ : OneVarTerm Symbol}
    (h : φ ∈ wordOf L g) : φ ∈ L :=
  (decomposes_wordOf hL g).over φ h

/-! ## Heights -/

/-- **A term of level `n` and base `g₀` has height at most `n k + hgt(g₀)`**, when the letters
have height at most `k`. -/
theorem height_le_levelOf (hL : Letters L) {k : Nat} (hk : ∀ φ ∈ L, φ.height ≤ k)
    (g : Term Symbol) :
    ProtectedFork.height g ≤ levelOf L g * k + ProtectedFork.height (baseOf L g) := by
  have h := height_subst_prod_le (baseOf L g) fun φ hφ => hk φ (mem_wordOf hL (g := g) hφ)
  rwa [subst_wordOf hL g] at h

/-- **A term of height `h'` has level at most `h'`**: each letter raises the height. -/
theorem levelOf_le_height (hL : Letters L) (g : Term Symbol) :
    levelOf L g ≤ ProtectedFork.height g := by
  have key : ∀ (w : List (OneVarTerm Symbol)) (g₀ : Term Symbol), (∀ φ ∈ w, φ ∈ L) →
      w.length ≤ ProtectedFork.height ((prod w).subst g₀) := by
    intro w g₀ hw
    induction w with
    | nil => exact Nat.zero_le _
    | cons φ w ih =>
      have hφ := hw φ List.mem_cons_self
      have h₁ := ih fun ψ hψ => hw ψ (List.mem_cons_of_mem φ hψ)
      have h₂ := lt_height_subst ((prod w).subst g₀) (hL.hasVar φ hφ) (hL.ne_var φ hφ)
      rw [List.length_cons, prod_cons, subst_mul]
      omega
  have := key (wordOf L g) (baseOf L g) fun φ hφ => mem_wordOf hL hφ
  rwa [subst_wordOf hL] at this

/-- **The level and the height of the base add up to at most the height**: each letter raises the
height. -/
theorem levelOf_add_height_baseOf_le (hL : Letters L) (g : Term Symbol) :
    levelOf L g + ProtectedFork.height (baseOf L g) ≤ ProtectedFork.height g := by
  have key : ∀ (w : List (OneVarTerm Symbol)) (g₀ : Term Symbol), (∀ φ ∈ w, φ ∈ L) →
      w.length + ProtectedFork.height g₀ ≤ ProtectedFork.height ((prod w).subst g₀) := by
    intro w g₀ hw
    induction w with
    | nil => simp
    | cons φ w ih =>
      have hφ := hw φ List.mem_cons_self
      have h₁ := ih fun ψ hψ => hw ψ (List.mem_cons_of_mem φ hψ)
      have h₂ := lt_height_subst ((prod w).subst g₀) (hL.hasVar φ hφ) (hL.ne_var φ hφ)
      rw [List.length_cons, prod_cons, subst_mul]
      omega
  have := key (wordOf L g) (baseOf L g) fun φ hφ => mem_wordOf hL hφ
  rwa [subst_wordOf hL] at this

/-- **A word of letters is determined by its product.** -/
theorem prod_injective (hL : Letters L) {w w' : List (OneVarTerm Symbol)}
    (hw : ∀ φ ∈ w, φ ∈ L) (hw' : ∀ φ ∈ w', φ ∈ L) (h : prod w = prod w') : w = w' := by
  have e := wordOf_subst_prod hL hw (.var 0)
  have e' := wordOf_subst_prod hL hw' (.var 0)
  rw [h, e'] at e
  exact (List.append_cancel_right e).symm

/-! ## Letters on ground terms -/

/-- **Substituting into `t[g/y]` substitutes into `g`**: `t[g/y]σ = t[gσ/y]`, as `y` is the only
variable of `t`. -/
theorem subst_termSubst (σ : Nat → Term Symbol) (g : Term Symbol) :
    ∀ φ : OneVarTerm Symbol, (φ.subst g).subst σ = φ.subst (g.subst σ)
  | .var => rfl
  | .symbol _ => rfl
  | .pair a b => by
    rw [subst_pair, subst_pair, Term.subst_pair, subst_termSubst σ g a, subst_termSubst σ g b]

/-- **Letters, as printed** (Paper IV, Section 7, row 7 of Theorem 7.12): one-variable terms other
than `y`, with `φ[g/y] ≠ φ'[g'/y]` for all letters `φ ≠ φ'` and ground terms `g` and `g'`. -/
structure LettersGround (L : List (OneVarTerm Symbol)) : Prop where
  /-- `y` occurs in each letter. -/
  hasVar : ∀ φ ∈ L, φ.HasVar
  /-- No letter is `y`. -/
  ne_var : ∀ φ ∈ L, φ ≠ .var
  /-- Two different letters have no common value on ground terms. -/
  apart : ∀ φ ∈ L, ∀ φ' ∈ L, φ ≠ φ' → ∀ g g' : Term Symbol, g.vars = [] → g'.vars = [] →
    φ.subst g ≠ φ'.subst g'

/-- A term with a symbol at each place of a variable is ground. -/
theorem vars_subst_symbol (z : Symbol) :
    ∀ g : Term Symbol, (g.subst fun _ => .symbol z).vars = []
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair a b => by
    simp only [Term.subst_pair, Term.vars, vars_subst_symbol z a, vars_subst_symbol z b,
      List.append_nil]

/-- **The condition on the letters may be read on all terms**: letters as printed, with ground
terms `g` and `g'`, have no common value on any terms either. This needs a symbol `z`: the paper's
`nil`, a symbol of `Sym` (Paper IV, Section 7, opening), is used exactly here. Putting `z` at every
variable of two terms with a common value keeps the two values equal and makes the terms ground. -/
theorem letters_iff_ground (z : Symbol) : Letters L ↔ LettersGround L := by
  constructor
  · intro h
    exact ⟨h.hasVar, h.ne_var, fun φ hφ φ' hφ' hne g g' _ _ => h.apart φ hφ φ' hφ' hne g g'⟩
  · intro h
    refine ⟨h.hasVar, h.ne_var, fun φ hφ φ' hφ' hne g g' e => ?_⟩
    have e' := congrArg (Term.subst fun _ => (.symbol z : Term Symbol)) e
    rw [subst_termSubst, subst_termSubst] at e'
    exact h.apart φ hφ φ' hφ' hne _ _ (vars_subst_symbol z g) (vars_subst_symbol z g') e'

/-! ## Factorisation over the letters -/

/-- **The subterm of `t` at the first place of `y` in `φ`**, when `t` has one there. -/
def atVar : OneVarTerm Symbol → OneVarTerm Symbol → Option (OneVarTerm Symbol)
  | .var, t => some t
  | .symbol _, _ => none
  | .pair a b, .pair c d => (atVar a c).orElse fun _ => atVar b d
  | .pair _ _, _ => none

/-- A term in `y` without `y` has no place of `y` to read. -/
theorem atVar_of_not_hasVar : ∀ {φ : OneVarTerm Symbol}, ¬ φ.HasVar → ∀ t, atVar φ t = none
  | .var, h, _ => absurd trivial h
  | .symbol _, _, _ => rfl
  | .pair a b, h, t => by
    have ha : ¬ a.HasVar := fun h' => h (Or.inl h')
    have hb : ¬ b.HasVar := fun h' => h (Or.inr h')
    cases t with
    | pair c d => simp only [atVar, atVar_of_not_hasVar ha, atVar_of_not_hasVar hb,
        Option.orElse_none]
    | var => rfl
    | symbol _ => rfl

/-- **What is put for `y` is read at its first place.** -/
theorem atVar_mul : ∀ {φ : OneVarTerm Symbol}, φ.HasVar → ∀ s, atVar φ (φ.mul s) = some s
  | .var, _, _ => rfl
  | .pair a b, h, s => by
    rw [pair_mul, atVar]
    by_cases ha : a.HasVar
    · rw [atVar_mul ha s, Option.orElse_some]
    · rw [atVar_of_not_hasVar ha, Option.orElse_none]
      exact atVar_mul (h.resolve_left ha) s

section Factorisation

variable [DecidableEq Symbol]

-- Derived here rather than on the inductive, whose module (Width/OneVariableTerms.lean) is row 6's.
deriving instance DecidableEq for OneVarTerm

/-- **Left division**: the term `s` with `φ s = t`, when the subterm of `t` at the first place of
`y` in `φ` is one. -/
def divLeft (φ t : OneVarTerm Symbol) : Option (OneVarTerm Symbol) :=
  match atVar φ t with
  | some s => if φ.mul s = t then some s else none
  | none => none

/-- Left division divides. -/
theorem mul_divLeft {φ t s : OneVarTerm Symbol} (h : divLeft φ t = some s) : φ.mul s = t := by
  unfold divLeft at h
  split at h
  · split at h
    · exact Option.some.inj h ▸ ‹φ.mul _ = t›
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- Left division finds the quotient by a one-variable term. -/
theorem divLeft_mul {φ : OneVarTerm Symbol} (h : φ.HasVar) (s : OneVarTerm Symbol) :
    divLeft φ (φ.mul s) = some s := by
  simp only [divLeft, atVar_mul h s, ↓reduceIte]

/-- **One step of the search for a word**: the first letter that divides `t` on the left, followed
by the word `f` finds for the quotient. -/
def wordStep (L : List (OneVarTerm Symbol))
    (f : OneVarTerm Symbol → Option (List (OneVarTerm Symbol))) (t : OneVarTerm Symbol) :
    Option (List (OneVarTerm Symbol)) :=
  L.findSome? fun φ => (divLeft φ t).bind fun s => (f s).map (φ :: ·)

/-- **The word of letters of a one-variable term**, with `n` divisions at most: `y` has the empty
word, and another term the first letter that divides it on the left, followed by the word of the
quotient. -/
def wordIn (L : List (OneVarTerm Symbol)) : Nat → OneVarTerm Symbol →
    Option (List (OneVarTerm Symbol))
  | _, .var => some []
  | 0, .symbol _ => none
  | 0, .pair _ _ => none
  | n + 1, .symbol a => wordStep L (wordIn L n) (.symbol a)
  | n + 1, .pair a b => wordStep L (wordIn L n) (.pair a b)

/-- A term other than `y` is searched one letter at a time. -/
theorem wordIn_succ {n : Nat} {t : OneVarTerm Symbol} (ht : t ≠ .var) :
    wordIn L (n + 1) t = wordStep L (wordIn L n) t := by
  cases t with
  | var => exact absurd rfl ht
  | symbol a => rfl
  | pair a b => rfl

/-- Without divisions left, a term other than `y` has no word found. -/
theorem wordIn_zero {t : OneVarTerm Symbol} (ht : t ≠ .var) : wordIn L 0 t = none := by
  cases t with
  | var => exact absurd rfl ht
  | symbol a => rfl
  | pair a b => rfl

/-- **The level of a one-variable term**: the length of its word of letters, or `0` when it has
none. -/
def levelIn (L : List (OneVarTerm Symbol)) (t : OneVarTerm Symbol) : Nat :=
  match wordIn L t.height t with
  | some w => w.length
  | none => 0

/-- A word found is a word of letters whose product is the term. -/
theorem wordIn_eq_some : ∀ {n : Nat} {t : OneVarTerm Symbol} {w : List (OneVarTerm Symbol)},
    wordIn L n t = some w → (∀ φ ∈ w, φ ∈ L) ∧ prod w = t
  | n, t, w, h => by
    by_cases ht : t = .var
    · subst ht
      have e : wordIn L n .var = some [] := by cases n <;> rfl
      rw [e, Option.some.injEq] at h
      subst h
      exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
    · cases n with
      | zero => rw [wordIn_zero ht] at h; exact absurd h (by simp)
      | succ n =>
        rw [wordIn_succ ht, wordStep] at h
        obtain ⟨φ, hφ, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h₁, h₂⟩ := wordIn_eq_some hw'
        refine ⟨fun ψ hψ => ?_, by rw [prod_cons, h₂, mul_divLeft hs]⟩
        rcases List.mem_cons.mp hψ with rfl | hψ
        · exact hφ
        · exact h₁ ψ hψ

/-- **The word of letters of a product of letters is found**, with enough divisions: the only
letter that divides it on the left is its first one. -/
theorem wordIn_prod (hL : Letters L) :
    ∀ {w : List (OneVarTerm Symbol)} {n : Nat}, (∀ φ ∈ w, φ ∈ L) → w.length ≤ n →
      wordIn L n (prod w) = some w
  | [], n, _, _ => by cases n <;> rfl
  | φ :: w, n, hw, hn => by
    have hφ := hw φ List.mem_cons_self
    have hw' : ∀ ψ ∈ w, ψ ∈ L := fun ψ hψ => hw ψ (List.mem_cons_of_mem φ hψ)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have hm : w.length ≤ m := by simp only [List.length_cons] at hn; omega
    have hne : prod (φ :: w) ≠ .var := by
      intro e
      have := lt_height_mul (prod w) (hL.hasVar φ hφ) (hL.ne_var φ hφ)
      rw [← prod_cons, e] at this
      exact absurd this (by simp [height])
    have key_self : ((divLeft φ (prod (φ :: w))).bind fun s => (wordIn L m s).map (φ :: ·)) =
        some (φ :: w) := by
      rw [prod_cons, divLeft_mul (hL.hasVar φ hφ), Option.bind_some, wordIn_prod hL hw' hm,
        Option.map_some]
    have key_ne : ∀ ψ ∈ L, ψ ≠ φ →
        ((divLeft ψ (prod (φ :: w))).bind fun s => (wordIn L m s).map (ψ :: ·)) = none := by
      intro ψ hψ hne'
      cases hd : divLeft ψ (prod (φ :: w)) with
      | none => rfl
      | some s =>
        have e := mul_divLeft hd
        rw [prod_cons] at e
        have e' := congrArg (fun t : OneVarTerm Symbol => t.subst (Term.var 0)) e
        simp only [subst_mul] at e'
        exact absurd e' (hL.apart ψ hψ φ hφ hne' _ _)
    have hfs : ∀ l : List (OneVarTerm Symbol), (∀ ψ ∈ l, ψ ∈ L) → φ ∈ l →
        l.findSome? (fun ψ => (divLeft ψ (prod (φ :: w))).bind fun s =>
          (wordIn L m s).map (ψ :: ·)) = some (φ :: w) := by
      intro l hl hφl
      induction l with
      | nil => exact absurd hφl List.not_mem_nil
      | cons ψ l ih =>
        by_cases hψφ : ψ = φ
        · subst hψφ
          rw [List.findSome?_cons, key_self]
        · rw [List.findSome?_cons, key_ne ψ (hl ψ List.mem_cons_self) hψφ]
          exact ih (fun χ hχ => hl χ (List.mem_cons_of_mem ψ hχ))
            ((List.mem_cons.mp hφl).resolve_left fun e => hψφ e.symm)
    rw [wordIn_succ hne, wordStep]
    exact hfs L (fun ψ hψ => hψ) hφ

/-- **The level of a product of letters is the length of its word.** -/
theorem levelIn_prod (hL : Letters L) {w : List (OneVarTerm Symbol)} (hw : ∀ φ ∈ w, φ ∈ L) :
    levelIn L (prod w) = w.length := by
  have hle := length_le_height_prod fun φ hφ => ⟨hL.hasVar φ (hw φ hφ), hL.ne_var φ (hw φ hφ)⟩
  simp only [levelIn, wordIn_prod hL hw hle]

/-- **A term factors over the letters**, decided by the search for its word. -/
theorem wordIn_isSome_iff (hL : Letters L) (t : OneVarTerm Symbol) :
    (wordIn L t.height t).isSome ↔ ∃ w, (∀ φ ∈ w, φ ∈ L) ∧ prod w = t := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    exact ⟨w, wordIn_eq_some hw⟩
  · rintro ⟨w, hw, rfl⟩
    have hle := length_le_height_prod fun φ hφ => ⟨hL.hasVar φ (hw φ hφ), hL.ne_var φ (hw φ hφ)⟩
    rw [wordIn_prod hL hw hle]
    rfl

end Factorisation

end OneVarTerm

end Matchings
end Contraction
