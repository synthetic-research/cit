import TranscendentalSyntax.Terms.Size

/-!
# Terms in one variable

Paper IV (Resources), Appendix A.6, "Row 5: pure terms" and "Row 6: one variable": a term is a
*one-variable term* when `y` is its only variable and occurs in it at least once. For such terms
the product `t t' := t[t'/y]` is associative, with unit `y`. A one-variable term other than `y`
is *irreducible* when it is not the product of two one-variable terms other than `y`. The proof
of row 6 calls the irreducible factors of the terms of its free links *letters*.

* **Terms in `y`** (`OneVarTerm`): a term whose only variable is `y`, which need not occur, given
  by its shape; `t[g/y]` is `OneVarTerm.subst t g`, for any term `g`, and the product is
  `OneVarTerm.mul` (`subst_mul`, `mul_assoc`, `var_mul`, `mul_var`). `y` occurs in `t` when
  `t.HasVar`; the one-variable terms are the terms in `y` with `HasVar`.
* **Injectivity and heights.** A one-variable term is injective, on all terms
  (`subst_injective`, `mul_injective`). Substitution adds at most the height of what is put in
  (`height_subst_le`), and a one-variable term other than `y` raises it by at least one
  (`lt_height_subst`).
* **Comparison from the root** (`eq_or_subst_eq`): if `t[g/y] = t'[g'/y]`, then `t = t'`, or
  `g = s[g'/y]` for a subterm `s ≠ y` of `t'`, or `g' = s[g/y]` for a subterm `s ≠ y` of `t`. The
  two terms are compared from the root down to the first place where one of them is `y`.
* **Equal values at one argument** (`exists_subst_eq_of_ne`, `height_le_of_subst_eq_subst`), a
  lemma of the Lean proof: if `t[a/y] = t'[a/y]` with `t ≠ t'`, then `a` is a ground subterm of `t`
  or of `t'`, so its height is at most theirs.
* **Common values of letters** (`height_subst_le_of_irreducible`): if `φ[g/y] = φ'[g'/y]` for two
  different irreducible terms of height at most `k`, the common value has height at most `3k`.
* **Factors** (`exists_factors`, `length_le_height_prod`): every one-variable term is the product
  of a list of irreducible ones, each of height at most its own, and the list has at most its
  height of members.

**Differences from the paper.** The paper bounds the common values of two different letters by
showing that they have at most one, through principal unifiers: a common value with a variable would
make one letter a left factor of the other, by the second case of Lemma "Right factors". Here the
comparison from the root and the lemma on equal values at one argument, two lemmas of the Lean
proof, replace that step: they bound the height of every common value directly, with no unifier and
no use of Lemma "Right factors", whose second case stays by hand. The factors are not shown to be
unique, which the proof of row 6 does not need.

Uses, from the core: `ProtectedFork.height`; `Term` with `pair`, `pair.injEq`, `symbol` and
`symbol.injEq`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe v

/-- **A term in the variable `y`** (Paper IV, Appendix A.6, "Row 6: one variable"): a term whose
only variable is `y`, which need not occur, given by its shape. -/
inductive OneVarTerm (Symbol : Type v) where
  /-- The variable `y`. -/
  | var : OneVarTerm Symbol
  /-- A symbol. -/
  | symbol : Symbol → OneVarTerm Symbol
  /-- A pair of terms in `y`. -/
  | pair : OneVarTerm Symbol → OneVarTerm Symbol → OneVarTerm Symbol

namespace OneVarTerm

variable {Symbol : Type v}

/-! ## Substitution, product and height -/

/-- **`t[g/y]`**: the term `t` with `g` at each place of `y`. -/
def subst : OneVarTerm Symbol → Term Symbol → Term Symbol
  | .var, g => g
  | .symbol a, _ => .symbol a
  | .pair a b, g => .pair (a.subst g) (b.subst g)

/-- **The product** `t t' := t[t'/y]` of two terms in `y`. -/
def mul : OneVarTerm Symbol → OneVarTerm Symbol → OneVarTerm Symbol
  | .var, t' => t'
  | .symbol a, _ => .symbol a
  | .pair a b, t' => .pair (a.mul t') (b.mul t')

/-- **The height** of a term in `y`: `0` for a leaf, and one more than the larger of the two
heights for a pair. -/
def height : OneVarTerm Symbol → Nat
  | .var => 0
  | .symbol _ => 0
  | .pair a b => 1 + max a.height b.height

/-- **The number of nodes** of a term in `y`. -/
def nodes : OneVarTerm Symbol → Nat
  | .var => 1
  | .symbol _ => 1
  | .pair a b => 1 + a.nodes + b.nodes

/-- **`y` occurs** in `t`: then `t` is a one-variable term. -/
def HasVar : OneVarTerm Symbol → Prop
  | .var => True
  | .symbol _ => False
  | .pair a b => a.HasVar ∨ b.HasVar

/-- **Subterms**: `IsSub s t` when `s` is a subterm of `t`, `t` itself included. -/
inductive IsSub : OneVarTerm Symbol → OneVarTerm Symbol → Prop
  /-- A term is a subterm of itself. -/
  | refl (t : OneVarTerm Symbol) : IsSub t t
  /-- A subterm of the left side of a pair is a subterm of the pair. -/
  | left {s a : OneVarTerm Symbol} (b : OneVarTerm Symbol) : IsSub s a → IsSub s (.pair a b)
  /-- A subterm of the right side of a pair is a subterm of the pair. -/
  | right {s b : OneVarTerm Symbol} (a : OneVarTerm Symbol) : IsSub s b → IsSub s (.pair a b)

/-- **The product of a list** of terms in `y`, from the left: `φ₁ ⋯ φₙ`, and `y` for the empty
list. -/
def prod : List (OneVarTerm Symbol) → OneVarTerm Symbol
  | [] => .var
  | φ :: l => φ.mul (prod l)

/-- **An irreducible term** (Paper IV, Appendix A.6, "Row 5: pure terms"): a one-variable term
other than `y` that is not the product of two one-variable terms other than `y`. -/
structure Irreducible (t : OneVarTerm Symbol) : Prop where
  /-- It is not `y`. -/
  ne_var : t ≠ .var
  /-- `y` occurs in it. -/
  hasVar : t.HasVar
  /-- One of two one-variable factors of it is `y`. -/
  eq_var_or_eq_var : ∀ a b : OneVarTerm Symbol, a.HasVar → b.HasVar → a.mul b = t →
    a = .var ∨ b = .var

/-- `y[g/y] = g`. -/
@[simp] theorem subst_var (g : Term Symbol) : (OneVarTerm.var : OneVarTerm Symbol).subst g = g :=
  rfl

/-- A symbol is left as it is. -/
@[simp] theorem subst_symbol (a : Symbol) (g : Term Symbol) :
    (OneVarTerm.symbol a).subst g = .symbol a := rfl

/-- `(a, b)[g/y] = (a[g/y], b[g/y])`. -/
@[simp] theorem subst_pair (a b : OneVarTerm Symbol) (g : Term Symbol) :
    (OneVarTerm.pair a b).subst g = .pair (a.subst g) (b.subst g) := rfl

/-- `y` is a left unit of the product. -/
@[simp] theorem var_mul (t : OneVarTerm Symbol) : OneVarTerm.var.mul t = t := rfl

/-- The product of a symbol is the symbol. -/
@[simp] theorem symbol_mul (a : Symbol) (t : OneVarTerm Symbol) :
    (OneVarTerm.symbol a).mul t = .symbol a := rfl

/-- The product of a pair is the pair of the products. -/
@[simp] theorem pair_mul (a b t : OneVarTerm Symbol) :
    (OneVarTerm.pair a b).mul t = .pair (a.mul t) (b.mul t) := rfl

/-- `y` is a right unit of the product. -/
@[simp] theorem mul_var : ∀ t : OneVarTerm Symbol, t.mul .var = t
  | .var => rfl
  | .symbol _ => rfl
  | .pair a b => by rw [pair_mul, mul_var a, mul_var b]

/-- **The product is the substitution**: `(t t')[g/y] = t[t'[g/y]/y]`. -/
theorem subst_mul (t' : OneVarTerm Symbol) (g : Term Symbol) :
    ∀ t : OneVarTerm Symbol, (t.mul t').subst g = t.subst (t'.subst g)
  | .var => rfl
  | .symbol _ => rfl
  | .pair a b => by rw [pair_mul, subst_pair, subst_pair, subst_mul t' g a, subst_mul t' g b]

/-- **The product is associative.** -/
theorem mul_assoc (b c : OneVarTerm Symbol) :
    ∀ a : OneVarTerm Symbol, (a.mul b).mul c = a.mul (b.mul c)
  | .var => rfl
  | .symbol _ => rfl
  | .pair a₁ a₂ => by rw [pair_mul, pair_mul, pair_mul, mul_assoc b c a₁, mul_assoc b c a₂]

/-- The product of the empty list is `y`. -/
@[simp] theorem prod_nil : prod ([] : List (OneVarTerm Symbol)) = .var := rfl

/-- The product of `φ :: l` is `φ` times the product of `l`. -/
@[simp] theorem prod_cons (φ : OneVarTerm Symbol) (l : List (OneVarTerm Symbol)) :
    prod (φ :: l) = φ.mul (prod l) := rfl

/-- The product of a concatenation is the product of the products. -/
theorem prod_append (l₂ : List (OneVarTerm Symbol)) :
    ∀ l₁ : List (OneVarTerm Symbol), prod (l₁ ++ l₂) = (prod l₁).mul (prod l₂)
  | [] => rfl
  | φ :: l₁ => by rw [List.cons_append, prod_cons, prod_cons, prod_append l₂ l₁, mul_assoc]

/-- `y` occurs in a product exactly when it occurs in both factors. -/
theorem hasVar_mul_iff (t' : OneVarTerm Symbol) :
    ∀ t : OneVarTerm Symbol, (t.mul t').HasVar ↔ t.HasVar ∧ t'.HasVar
  | .var => by simp [HasVar]
  | .symbol _ => by simp [HasVar]
  | .pair a b => by
    rw [pair_mul]
    change (a.mul t').HasVar ∨ (b.mul t').HasVar ↔ (a.HasVar ∨ b.HasVar) ∧ t'.HasVar
    rw [hasVar_mul_iff t' a, hasVar_mul_iff t' b]
    constructor
    · rintro (h | h)
      · exact ⟨Or.inl h.1, h.2⟩
      · exact ⟨Or.inr h.1, h.2⟩
    · rintro ⟨h | h, h'⟩
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩

/-- `y` occurs in a product of one-variable terms. -/
theorem hasVar_prod : ∀ {l : List (OneVarTerm Symbol)}, (∀ φ ∈ l, φ.HasVar) → (prod l).HasVar
  | [], _ => trivial
  | φ :: _, h => (hasVar_mul_iff _ φ).mpr
      ⟨h φ List.mem_cons_self, hasVar_prod fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)⟩

/-- A one-variable term other than `y` is a pair. -/
theorem exists_pair_of_hasVar : ∀ {t : OneVarTerm Symbol}, t.HasVar → t ≠ .var →
    ∃ a b, t = .pair a b
  | .var, _, h => absurd rfl h
  | .pair a b, _, _ => ⟨a, b, rfl⟩

/-- The height of a pair of terms. -/
theorem termHeight_pair (a b : Term Symbol) :
    ProtectedFork.height (Term.pair a b) =
      1 + max (ProtectedFork.height a) (ProtectedFork.height b) := rfl

/-- **Substitution adds at most the height of what is put in**: `hgt(t[g/y]) ≤ hgt(t) + hgt(g)`. -/
theorem height_subst_le (g : Term Symbol) :
    ∀ t : OneVarTerm Symbol, ProtectedFork.height (t.subst g) ≤ t.height + ProtectedFork.height g
  | .var => by simp [height]
  | .symbol _ => by simp [height, ProtectedFork.height]
  | .pair a b => by
    have ha := height_subst_le g a
    have hb := height_subst_le g b
    rw [subst_pair, termHeight_pair, height]
    omega

/-- **What is put in sits inside**: if `y` occurs in `t`, then `hgt(g) ≤ hgt(t[g/y])`. -/
theorem le_height_subst (g : Term Symbol) :
    ∀ {t : OneVarTerm Symbol}, t.HasVar → ProtectedFork.height g ≤ ProtectedFork.height (t.subst g)
  | .var, _ => Nat.le_refl _
  | .pair a b, h => by
    rw [subst_pair, termHeight_pair]
    rcases h with h | h
    · have := le_height_subst g h
      omega
    · have := le_height_subst g h
      omega

/-- **A one-variable term other than `y` raises heights**: `hgt(g) < hgt(t[g/y])`. -/
theorem lt_height_subst (g : Term Symbol) {t : OneVarTerm Symbol} (h : t.HasVar)
    (hne : t ≠ .var) : ProtectedFork.height g < ProtectedFork.height (t.subst g) := by
  obtain ⟨a, b, rfl⟩ := exists_pair_of_hasVar h hne
  rw [subst_pair, termHeight_pair]
  rcases h with h | h
  · have := le_height_subst g h
    omega
  · have := le_height_subst g h
    omega

/-- A term in `y` without `y` gives one term whatever is put in, of its own height. -/
theorem height_subst_of_not_hasVar (g : Term Symbol) :
    ∀ {t : OneVarTerm Symbol}, ¬ t.HasVar → ProtectedFork.height (t.subst g) = t.height
  | .var, h => absurd trivial h
  | .symbol _, _ => rfl
  | .pair a b, h => by
    have ha : ¬ a.HasVar := fun h' => h (Or.inl h')
    have hb : ¬ b.HasVar := fun h' => h (Or.inr h')
    rw [subst_pair, termHeight_pair, height_subst_of_not_hasVar g ha,
      height_subst_of_not_hasVar g hb, height]

/-- **The height of a product** is at most the sum of the heights. -/
theorem height_mul_le (t' : OneVarTerm Symbol) :
    ∀ t : OneVarTerm Symbol, (t.mul t').height ≤ t.height + t'.height
  | .var => by simp [height]
  | .symbol _ => by simp [height]
  | .pair a b => by
    have ha := height_mul_le t' a
    have hb := height_mul_le t' b
    rw [pair_mul, height, height]
    omega

/-- A factor on the left has at most the height of the product. -/
theorem height_le_height_mul (t' : OneVarTerm Symbol) :
    ∀ t : OneVarTerm Symbol, t.height ≤ (t.mul t').height
  | .var => Nat.zero_le _
  | .symbol _ => Nat.le_refl _
  | .pair a b => by
    have ha := height_le_height_mul t' a
    have hb := height_le_height_mul t' b
    rw [pair_mul, height, height]
    omega

/-- A factor on the right has at most the height of the product, when `y` occurs on the left. -/
theorem le_height_mul (t' : OneVarTerm Symbol) :
    ∀ {t : OneVarTerm Symbol}, t.HasVar → t'.height ≤ (t.mul t').height
  | .var, _ => Nat.le_refl _
  | .pair a b, h => by
    rw [pair_mul, height]
    rcases h with h | h
    · have := le_height_mul t' h
      omega
    · have := le_height_mul t' h
      omega

/-- A one-variable factor other than `y` on the left raises the height of the right factor. -/
theorem lt_height_mul (t' : OneVarTerm Symbol) {t : OneVarTerm Symbol} (h : t.HasVar)
    (hne : t ≠ .var) : t'.height < (t.mul t').height := by
  obtain ⟨a, b, rfl⟩ := exists_pair_of_hasVar h hne
  rw [pair_mul, height]
  rcases h with h | h
  · have := le_height_mul t' h
    omega
  · have := le_height_mul t' h
    omega

/-- **The length of a product**: a product of `n` one-variable terms other than `y` has height at
least `n`. -/
theorem length_le_height_prod : ∀ {l : List (OneVarTerm Symbol)},
    (∀ φ ∈ l, φ.HasVar ∧ φ ≠ .var) → l.length ≤ (prod l).height
  | [], _ => Nat.zero_le _
  | φ :: l, h => by
    have h₁ := length_le_height_prod fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)
    have h₂ := lt_height_mul (prod l) (h φ List.mem_cons_self).1 (h φ List.mem_cons_self).2
    rw [List.length_cons, prod_cons]
    omega

/-- **The height of `w[g/y]`** for a product `w` of terms of height at most `k`: at most `k` per
factor, plus the height of `g`. -/
theorem height_subst_prod_le {k : Nat} (g : Term Symbol) : ∀ {l : List (OneVarTerm Symbol)},
    (∀ φ ∈ l, φ.height ≤ k) →
      ProtectedFork.height ((prod l).subst g) ≤ l.length * k + ProtectedFork.height g
  | [], _ => by simp
  | φ :: l, h => by
    have h₁ := height_subst_prod_le g fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)
    have h₂ := height_subst_le ((prod l).subst g) φ
    have h₃ := h φ List.mem_cons_self
    rw [prod_cons, subst_mul, List.length_cons, Nat.succ_mul]
    omega

/-! ## Injectivity -/

/-- **A one-variable term is injective**: `t[g/y] = t[g'/y]` gives `g = g'`, for all terms. -/
theorem subst_injective : ∀ {t : OneVarTerm Symbol}, t.HasVar → ∀ {g g' : Term Symbol},
    t.subst g = t.subst g' → g = g'
  | .var, _, _, _, h => h
  | .pair a b, ht, _, _, h => by
    rw [subst_pair, subst_pair, Term.pair.injEq] at h
    rcases ht with ht | ht
    · exact subst_injective ht h.1
    · exact subst_injective ht h.2

/-- **The product is injective on the right** when `y` occurs on the left. -/
theorem mul_injective : ∀ {t : OneVarTerm Symbol}, t.HasVar → ∀ {a b : OneVarTerm Symbol},
    t.mul a = t.mul b → a = b
  | .var, _, _, _, h => h
  | .pair c d, ht, _, _, h => by
    rw [pair_mul, pair_mul, OneVarTerm.pair.injEq] at h
    rcases ht with ht | ht
    · exact mul_injective ht h.1
    · exact mul_injective ht h.2

/-- A term in `y` without `y` gives one term whatever is put in. -/
theorem subst_eq_of_not_hasVar : ∀ {t : OneVarTerm Symbol}, ¬ t.HasVar → ∀ (g g' : Term Symbol),
    t.subst g = t.subst g'
  | .var, h, _, _ => absurd trivial h
  | .symbol _, _, _, _ => rfl
  | .pair a b, h, g, g' => by
    rw [subst_pair, subst_pair, subst_eq_of_not_hasVar (fun h' => h (Or.inl h')) g g',
      subst_eq_of_not_hasVar (fun h' => h (Or.inr h')) g g']

/-! ## Comparison from the root and equal values at one argument -/

/-- A subterm has at most the height of the term. -/
theorem IsSub.height_le {s t : OneVarTerm Symbol} (h : IsSub s t) : s.height ≤ t.height := by
  induction h with
  | refl => exact Nat.le_refl _
  | left b _ ih =>
    rw [height]
    omega
  | right a _ ih =>
    rw [height]
    omega

/-- **Comparison from the root** (Paper IV, Appendix A.6, row 6): if `t[g/y] = t'[g'/y]`, then
`t = t'`, or `g = s[g'/y]` for a subterm `s ≠ y` of `t'`, or `g' = s[g/y]` for a subterm `s ≠ y`
of `t`: the first place, from the root down, where one of the two terms is `y` and the other is
not. -/
theorem eq_or_subst_eq : ∀ (t t' : OneVarTerm Symbol) {g g' : Term Symbol},
    t.subst g = t'.subst g' →
      t = t' ∨ (∃ s, IsSub s t' ∧ s ≠ .var ∧ g = s.subst g') ∨
        (∃ s, IsSub s t ∧ s ≠ .var ∧ g' = s.subst g)
  | .var, .var, _, _, _ => Or.inl rfl
  | .var, .symbol c, _, _, h => by
    refine Or.inr (Or.inl ⟨.symbol c, .refl _, ?_, h⟩)
    intro h'
    cases h'
  | .var, .pair a b, _, _, h => by
    refine Or.inr (Or.inl ⟨.pair a b, .refl _, ?_, h⟩)
    intro h'
    cases h'
  | .symbol c, .var, _, _, h => by
    refine Or.inr (Or.inr ⟨.symbol c, .refl _, ?_, h.symm⟩)
    intro h'
    cases h'
  | .pair a b, .var, _, _, h => by
    refine Or.inr (Or.inr ⟨.pair a b, .refl _, ?_, h.symm⟩)
    intro h'
    cases h'
  | .symbol a, .symbol a', _, _, h => by
    rw [subst_symbol, subst_symbol, Term.symbol.injEq] at h
    exact Or.inl (by rw [h])
  | .symbol _, .pair _ _, _, _, h => nomatch h
  | .pair _ _, .symbol _, _, _, h => nomatch h
  | .pair a b, .pair a' b', _, _, h => by
    rw [subst_pair, subst_pair, Term.pair.injEq] at h
    rcases eq_or_subst_eq a a' h.1 with ha | ⟨s, hs, hne, he⟩ | ⟨s, hs, hne, he⟩
    · rcases eq_or_subst_eq b b' h.2 with hb | ⟨s, hs, hne, he⟩ | ⟨s, hs, hne, he⟩
      · exact Or.inl (by rw [ha, hb])
      · exact Or.inr (Or.inl ⟨s, .right _ hs, hne, he⟩)
      · exact Or.inr (Or.inr ⟨s, .right _ hs, hne, he⟩)
    · exact Or.inr (Or.inl ⟨s, .left _ hs, hne, he⟩)
    · exact Or.inr (Or.inr ⟨s, .left _ hs, hne, he⟩)

/-- `a = t[a/y]` for a one-variable `t` only when `t = y`. -/
theorem eq_var_of_subst_eq {t : OneVarTerm Symbol} (ht : t.HasVar) {a : Term Symbol}
    (h : a = t.subst a) : t = .var :=
  Classical.byContradiction fun hne => by
    have hl := lt_height_subst a ht hne
    rw [← h] at hl
    exact Nat.lt_irrefl _ hl

/-- **Equal values at one argument**, a lemma of the Lean proof of row 6 that replaces the
principal-unifier step of Paper IV, Appendix A.6, row 6: if `t[a/y] = t'[a/y]` for two different
terms in `y`, then `a` is a ground subterm of `t` or of `t'`: `a = s[a/y]` for a subterm `s` of
one of them without `y`. -/
theorem exists_subst_eq_of_ne : ∀ (t t' : OneVarTerm Symbol) {a : Term Symbol},
    t.subst a = t'.subst a → t ≠ t' →
      ∃ s, (IsSub s t ∨ IsSub s t') ∧ ¬ s.HasVar ∧ a = s.subst a
  | .var, .var, _, _, hne => absurd rfl hne
  | .var, t', a, h, hne => by
    by_cases hv : t'.HasVar
    · exact absurd (eq_var_of_subst_eq hv h) (Ne.symm hne)
    · exact ⟨t', Or.inr (.refl _), hv, h⟩
  | .symbol c, .var, a, h, _ => ⟨_, Or.inl (.refl _), fun h' => h', h.symm⟩
  | .pair l r, .var, a, h, hne => by
    by_cases hv : (OneVarTerm.pair l r).HasVar
    · exact absurd (eq_var_of_subst_eq hv h.symm) hne
    · exact ⟨_, Or.inl (.refl _), hv, h.symm⟩
  | .symbol c, .symbol c', _, h, hne => by
    rw [subst_symbol, subst_symbol, Term.symbol.injEq] at h
    exact absurd (by rw [h]) hne
  | .symbol _, .pair _ _, _, h, _ => nomatch h
  | .pair _ _, .symbol _, _, h, _ => nomatch h
  | .pair l r, .pair l' r', a, h, hne => by
    rw [subst_pair, subst_pair, Term.pair.injEq] at h
    by_cases hl : l = l'
    · have hr : r ≠ r' := fun hr => hne (by rw [hl, hr])
      obtain ⟨s, hs, hv, he⟩ := exists_subst_eq_of_ne r r' h.2 hr
      rcases hs with hs | hs
      · exact ⟨s, Or.inl (.right _ hs), hv, he⟩
      · exact ⟨s, Or.inr (.right _ hs), hv, he⟩
    · obtain ⟨s, hs, hv, he⟩ := exists_subst_eq_of_ne l l' h.1 hl
      rcases hs with hs | hs
      · exact ⟨s, Or.inl (.left _ hs), hv, he⟩
      · exact ⟨s, Or.inr (.left _ hs), hv, he⟩

/-- **Equal values at one argument bound the argument**: if `t[a/y] = t'[a/y]` with `t ≠ t'`,
then `hgt(a)` is at most the larger height of `t` and `t'`. -/
theorem height_le_of_subst_eq_subst {t t' : OneVarTerm Symbol} {a : Term Symbol}
    (h : t.subst a = t'.subst a) (hne : t ≠ t') :
    ProtectedFork.height a ≤ max t.height t'.height := by
  obtain ⟨s, hs, hv, he⟩ := exists_subst_eq_of_ne t t' h hne
  have hh : ProtectedFork.height a = s.height :=
    (congrArg ProtectedFork.height he).trans (height_subst_of_not_hasVar a hv)
  rcases hs with hs | hs
  · have := hs.height_le
    omega
  · have := hs.height_le
    omega

/-- One case of the common values of letters: `φ[g/y] = φ'[g'/y]` with `g = s[g'/y]` for a
subterm `s ≠ y` of an irreducible `φ'` other than `φ`. -/
theorem height_subst_le_of_subst_eq {φ φ' : OneVarTerm Symbol} (hφ : φ.HasVar)
    (hφv : φ ≠ .var) (hφ' : φ'.Irreducible) {g g' : Term Symbol} (h : φ.subst g = φ'.subst g')
    {s : OneVarTerm Symbol} (hs : IsSub s φ') (hsv : s ≠ .var) (hg : g = s.subst g') {k : Nat}
    (hk : φ.height ≤ k) (hk' : φ'.height ≤ k) : ProtectedFork.height (φ.subst g) ≤ 3 * k := by
  have hsk := hs.height_le
  by_cases hs' : s.HasVar
  · have hne : φ.mul s ≠ φ' := fun he => by
      rcases hφ'.eq_var_or_eq_var φ s hφ hs' he with h' | h'
      · exact hφv h'
      · exact hsv h'
    have he : (φ.mul s).subst g' = φ'.subst g' := by rw [subst_mul, ← hg, h]
    have hg' := height_le_of_subst_eq_subst he hne
    have hm := height_mul_le s φ
    have hv := height_subst_le g' φ'
    rw [h]
    omega
  · have hg' : ProtectedFork.height g = s.height := by
      rw [hg]
      exact height_subst_of_not_hasVar g' hs'
    have hv := height_subst_le g φ
    omega

/-- **Common values of letters** (Paper IV, Appendix A.6, row 6): if `φ[g/y] = φ'[g'/y]` for two
different irreducible terms of height at most `k`, the common value has height at most `3k`. The
paper shows instead that two different letters have at most one common value. -/
theorem height_subst_le_of_irreducible {φ φ' : OneVarTerm Symbol} (hφ : φ.Irreducible)
    (hφ' : φ'.Irreducible) (hne : φ ≠ φ') {g g' : Term Symbol} (h : φ.subst g = φ'.subst g')
    {k : Nat} (hk : φ.height ≤ k) (hk' : φ'.height ≤ k) :
    ProtectedFork.height (φ.subst g) ≤ 3 * k := by
  rcases eq_or_subst_eq φ φ' h with he | ⟨s, hs, hsv, hg⟩ | ⟨s, hs, hsv, hg⟩
  · exact absurd he hne
  · exact height_subst_le_of_subst_eq hφ.hasVar hφ.ne_var hφ' h hs hsv hg hk hk'
  · rw [h]
    exact height_subst_le_of_subst_eq hφ'.hasVar hφ'.ne_var hφ h.symm hs hsv hg hk' hk

/-! ## Factors -/

/-- Every term in `y` has a node. -/
theorem nodes_pos : ∀ t : OneVarTerm Symbol, 0 < t.nodes
  | .var => Nat.one_pos
  | .symbol _ => Nat.one_pos
  | .pair a b => by
    rw [nodes]
    omega

/-- A pair has more nodes than one. -/
theorem one_lt_nodes {t : OneVarTerm Symbol} (h : t.HasVar) (hne : t ≠ .var) : 1 < t.nodes := by
  obtain ⟨a, b, rfl⟩ := exists_pair_of_hasVar h hne
  have := nodes_pos a
  rw [nodes]
  omega

/-- The product has at least the nodes of its left factor. -/
theorem nodes_le_nodes_mul (t' : OneVarTerm Symbol) :
    ∀ t : OneVarTerm Symbol, 1 ≤ t'.nodes → t.nodes ≤ (t.mul t').nodes
  | .var, h => h
  | .symbol _, _ => Nat.le_refl _
  | .pair a b, h => by
    have ha := nodes_le_nodes_mul t' a h
    have hb := nodes_le_nodes_mul t' b h
    rw [pair_mul, nodes, nodes]
    omega

/-- The product has more nodes than its left factor when `y` occurs in it and the right factor is
not a leaf. -/
theorem nodes_lt_nodes_mul (t' : OneVarTerm Symbol) (h' : 1 < t'.nodes) :
    ∀ {t : OneVarTerm Symbol}, t.HasVar → t.nodes < (t.mul t').nodes
  | .var, _ => h'
  | .pair a b, h => by
    have ha := nodes_le_nodes_mul t' a (by omega)
    have hb := nodes_le_nodes_mul t' b (by omega)
    rw [pair_mul, nodes, nodes]
    rcases h with h | h
    · have := nodes_lt_nodes_mul t' h' h
      omega
    · have := nodes_lt_nodes_mul t' h' h
      omega

/-- The product has at least the nodes of its right factor when `y` occurs on the left. -/
theorem le_nodes_mul (t' : OneVarTerm Symbol) :
    ∀ {t : OneVarTerm Symbol}, t.HasVar → t'.nodes ≤ (t.mul t').nodes
  | .var, _ => Nat.le_refl _
  | .pair a b, h => by
    rw [pair_mul, nodes]
    rcases h with h | h
    · have := le_nodes_mul t' h
      omega
    · have := le_nodes_mul t' h
      omega

/-- **Every one-variable term is a product of irreducible ones** (Paper IV, Appendix A.6, after
Lemma "Right factors"), each of height at most its own, by induction on the number of nodes. -/
theorem exists_factors (t : OneVarTerm Symbol) (ht : t.HasVar) :
    ∃ l : List (OneVarTerm Symbol), prod l = t ∧ ∀ φ ∈ l, φ.Irreducible ∧ φ.height ≤ t.height := by
  induction hn : t.nodes using Nat.strongRecOn generalizing t with
  | _ n ih =>
    by_cases hv : t = .var
    · exact ⟨[], hv.symm, fun _ h => nomatch h⟩
    by_cases hi : t.Irreducible
    · refine ⟨[t], mul_var t, fun φ hφ => ?_⟩
      rw [List.mem_singleton.mp hφ]
      exact ⟨hi, Nat.le_refl _⟩
    have hab : ∃ a b : OneVarTerm Symbol, a.HasVar ∧ b.HasVar ∧ a.mul b = t ∧ a ≠ .var ∧
        b ≠ .var :=
      Classical.byContradiction fun hno => hi ⟨hv, ht, fun a b ha hb he =>
        Classical.byContradiction fun hne =>
          hno ⟨a, b, ha, hb, he, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩⟩
    obtain ⟨a, b, ha, hb, rfl, hav, hbv⟩ := hab
    have hna := nodes_lt_nodes_mul b (one_lt_nodes hb hbv) ha
    have hnb : b.nodes < (a.mul b).nodes := by
      obtain ⟨c, d, rfl⟩ := exists_pair_of_hasVar ha hav
      rw [pair_mul, nodes]
      rcases ha with ha | ha
      · have := le_nodes_mul b ha
        omega
      · have := le_nodes_mul b ha
        omega
    obtain ⟨la, hla, hla'⟩ := ih a.nodes (by omega) a ha rfl
    obtain ⟨lb, hlb, hlb'⟩ := ih b.nodes (by omega) b hb rfl
    refine ⟨la ++ lb, by rw [prod_append, hla, hlb], fun φ hφ => ?_⟩
    rcases List.mem_append.mp hφ with h | h
    · exact ⟨(hla' φ h).1, Nat.le_trans (hla' φ h).2 (height_le_height_mul b a)⟩
    · exact ⟨(hlb' φ h).1, Nat.le_trans (hlb' φ h).2 (le_height_mul b ha)⟩

end OneVarTerm

end Matchings
end Contraction
