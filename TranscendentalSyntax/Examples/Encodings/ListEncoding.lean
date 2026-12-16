import TranscendentalSyntax.Terms.Lists
import TranscendentalSyntax.Interactions.Literals

/-!
# The list encoding of literals

The simplification series encoded signs and symbols in lists. With a designated symbol `nil`, and
lists as in `Terms/Lists`, it encodes the items of a clause as terms (`encodeItem`):

* a term `t` as itself;
* the literal `+c(t)` as the list `[c, [t]]`, and `−c(t)` as `[[t], c]` (`encodeLiteral`), where
  the symbol `c` is the atom `symbol c`, so a symbol is never a one-element list
  (`symbol_ne_list_singleton`);

and it links two terms through the pattern `[[x, y], [y, x]]`: two terms are *pattern-linkable*
(`PatternLinkable`) when, renamed apart, they are jointly an instance of the pattern
(`patternLinkable_iff_pattern`). The library makes literals their own type instead, and keeps the
encoding as a theorem (docs/reconstruction.md, §2.2 and §6, item 2). This module proves the
literal case; `Examples/Encodings/ListReading` proves the interaction case.

* Two literals are complementary exactly when their encodings are pattern-linkable
  (`complementary_iff_patternLinkable`).
* Two literals with the same sign never are, because a symbol is an atom and never a list
  (`not_patternLinkable_of_sign_eq`).
* A bare variable is pattern-linkable with every encoded literal
  (`patternLinkable_var_encodeLiteral`), and a two-element list `[u, w]` with `[w, u]`
  (`patternLinkable_list`); so is the open list `[c | x]`, which is neither a variable nor a list
  (`patternLinkable_open`).
* A term is pattern-linkable with some term exactly when it has a two-element list as an instance:
  when it is a variable, a two-element list `[a, b]`, or an open list `[a | x]` or `[a, b | x]`
  (`TwoListShaped`, `twoListShaped_iff`, `exists_patternLinkable_iff`). The side condition on a
  clause (`SideCondition`) excludes these shapes for its term items, and it holds exactly when no
  term item is pattern-linkable with anything (`sideCondition_iff`). So "neither a variable nor a
  two-element list" is not enough once terms may be open lists. A one-element list `[t]` always
  meets it (`not_twoListShaped_list_singleton`).

No source statement is proved here: the list calculus is the simplification series' encoding as
docs/reconstruction.md, §2.2, describes it.
-/

namespace TranscendentalSyntax

namespace Examples

namespace ListEncoding

universe u v

variable {Symbol : Type v}

/-! ## The encoding of items -/

/-- The encoding of a literal as a term: `+c(t)` is the list `[c, [t]]` and `−c(t)` is the list
`[[t], c]`, where the symbol `c` is the atom `symbol c`. -/
def encodeLiteral (nil : Symbol) : Literal Symbol → Term Symbol
  | ⟨.pos, c, t⟩ => Term.list nil [.symbol c, Term.list nil [t]]
  | ⟨.neg, c, t⟩ => Term.list nil [Term.list nil [t], .symbol c]

/-- The encoding of an item: a term encodes as itself, a literal as its list. -/
def encodeItem (nil : Symbol) : Item Symbol → Term Symbol
  | .term t => t
  | .literal a => encodeLiteral nil a

/-- The encoding of a clause, item by item: every item of the encoded clause is a term. -/
def encodeClause (nil : Symbol) (c : Clause Symbol) : Clause Symbol :=
  c.map fun x => .term (encodeItem nil x)

/-- The encoding of a programme, clause by clause. -/
def encodeProgramme {ι : Type u} (nil : Symbol) (P : ι → Clause Symbol) : ι → Clause Symbol :=
  fun i => encodeClause nil (P i)

section Encoding

variable {nil : Symbol}

theorem encodeLiteral_subst (ρ : Nat → Term Symbol) (a : Literal Symbol) :
    encodeLiteral nil (a.subst ρ) = (encodeLiteral nil a).subst ρ := by
  obtain ⟨s, c, t⟩ := a
  cases s <;> simp [encodeLiteral, Literal.subst]

theorem encodeLiteral_rename (f : Nat → Nat) (a : Literal Symbol) :
    encodeLiteral nil (a.rename f) = (encodeLiteral nil a).rename f :=
  encodeLiteral_subst _ a

theorem encodeItem_subst (ρ : Nat → Term Symbol) (x : Item Symbol) :
    encodeItem nil (x.subst ρ) = (encodeItem nil x).subst ρ := by
  cases x <;> simp [encodeItem, Item.subst, encodeLiteral_subst]

/-- The encoding of a literal is a two-element list. -/
theorem exists_encodeLiteral_eq (a : Literal Symbol) :
    ∃ u w, encodeLiteral nil a = Term.list nil [u, w] := by
  obtain ⟨s, c, t⟩ := a
  cases s
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- A symbol is an atom, never a one-element list. -/
theorem symbol_ne_list_singleton (c : Symbol) (t : Term Symbol) :
    (Term.symbol c : Term Symbol) ≠ Term.list nil [t] := by
  simp

/-- The encoding of literals is injective. -/
theorem encodeLiteral_injective {a b : Literal Symbol}
    (h : encodeLiteral nil a = encodeLiteral nil b) : a = b := by
  obtain ⟨s, c, t⟩ := a
  obtain ⟨s', c', t'⟩ := b
  cases s <;> cases s' <;> simp_all [encodeLiteral]

end Encoding

/-! ## Pattern-linkability -/

/-- The pattern `[[x, y], [y, x]]`, with `x` and `y` the variables `0` and `1`. -/
def pattern (nil : Symbol) : Term Symbol :=
  Term.list nil [Term.list nil [.var 0, .var 1], Term.list nil [.var 1, .var 0]]

/-- Two terms are *pattern-linkable* when, renamed apart, they are jointly an instance of the
pattern `[[x, y], [y, x]]` (`patternLinkable_iff_pattern`): an instance of the first is a
two-element list `[u, w]` and an instance of the second is `[w, u]`. -/
def PatternLinkable (nil : Symbol) (s s' : Term Symbol) : Prop :=
  ∃ ρ τ : Nat → Term Symbol, ∃ u w : Term Symbol,
    s.subst ρ = Term.list nil [u, w] ∧ s'.subst τ = Term.list nil [w, u]

section PatternLinkable

variable {nil : Symbol}

/-- Pattern-linkability is linking through the pattern `[[x, y], [y, x]]`: the two terms,
renamed apart, are the two elements of an instance of the pattern. -/
theorem patternLinkable_iff_pattern {s s' : Term Symbol} :
    PatternLinkable nil s s' ↔
      ∃ ρ τ σ : Nat → Term Symbol,
        Term.list nil [s.subst ρ, s'.subst τ] = (pattern nil).subst σ := by
  constructor
  · rintro ⟨ρ, τ, u, w, hs, hs'⟩
    refine ⟨ρ, τ, fun n => if n = 0 then u else w, ?_⟩
    simp [pattern, hs, hs']
  · rintro ⟨ρ, τ, σ, h⟩
    simp [pattern] at h
    exact ⟨ρ, τ, σ 0, σ 1, by simpa using h.1, by simpa using h.2⟩

theorem PatternLinkable.symm {s s' : Term Symbol} (h : PatternLinkable nil s s') :
    PatternLinkable nil s' s := by
  obtain ⟨ρ, τ, u, w, hs, hs'⟩ := h
  exact ⟨τ, ρ, w, u, hs', hs⟩

theorem patternLinkable_comm {s s' : Term Symbol} :
    PatternLinkable nil s s' ↔ PatternLinkable nil s' s :=
  ⟨PatternLinkable.symm, PatternLinkable.symm⟩

end PatternLinkable

/-! ## The literal case -/

section Literals

variable {nil : Symbol}

private theorem exists_swap_iff {x₁ x₂ y : Term Symbol} :
    (∃ u w, Term.list nil [x₁, x₂] = Term.list nil [u, w] ∧ y = Term.list nil [w, u]) ↔
      y = Term.list nil [x₂, x₁] := by
  constructor
  · rintro ⟨u, w, h, rfl⟩
    simp only [Term.list_cons, Term.list_nil, Term.pair.injEq, and_true] at h
    rw [h.1, h.2]
  · intro h
    exact ⟨x₁, x₂, rfl, h⟩

/-- **Decoding the pattern.** The encodings of two literals are `[u, w]` and `[w, u]` exactly when
the literals have opposite signs, the same symbol and the same argument. -/
theorem encodeLiteral_swap_iff {a b : Literal Symbol} :
    (∃ u w, encodeLiteral nil a = Term.list nil [u, w] ∧
        encodeLiteral nil b = Term.list nil [w, u]) ↔
      a.sign ≠ b.sign ∧ a.symbol = b.symbol ∧ a.arg = b.arg := by
  obtain ⟨s, c, t⟩ := a
  obtain ⟨s', c', t'⟩ := b
  cases s <;> cases s' <;> simp only [encodeLiteral] <;> rw [exists_swap_iff] <;>
    simp [eq_comm, and_comm]

/-- **The literal case.** Two literals are complementary exactly when their encodings are
pattern-linkable. -/
theorem complementary_iff_patternLinkable {a b : Literal Symbol} :
    a.Complementary b ↔ PatternLinkable nil (encodeLiteral nil a) (encodeLiteral nil b) := by
  constructor
  · rintro ⟨hs, hc, ρ, τ, h⟩
    obtain ⟨u, w, hu, hw⟩ := (encodeLiteral_swap_iff (a := a.subst ρ) (b := b.subst τ)).mpr
      ⟨hs, hc, h⟩
    exact ⟨ρ, τ, u, w, by rw [← encodeLiteral_subst, hu], by rw [← encodeLiteral_subst, hw]⟩
  · rintro ⟨ρ, τ, u, w, hu, hw⟩
    rw [← encodeLiteral_subst] at hu hw
    obtain ⟨hs, hc, h⟩ := encodeLiteral_swap_iff.mp ⟨u, w, hu, hw⟩
    exact ⟨hs, hc, ρ, τ, h⟩

/-- **Same sign.** Two literals with the same sign are never pattern-linkable: the pattern would
make the symbol of one, an atom, equal to the one-element list `[t]` of the other
(`symbol_ne_list_singleton`). This is why no side condition on symbols is needed: a symbol is
never a list. -/
theorem not_patternLinkable_of_sign_eq {a b : Literal Symbol} (h : a.sign = b.sign) :
    ¬ PatternLinkable nil (encodeLiteral nil a) (encodeLiteral nil b) := by
  obtain ⟨s, c, t⟩ := a
  obtain ⟨s', c', t'⟩ := b
  rintro ⟨ρ, τ, u, w, hu, hw⟩
  rw [← encodeLiteral_subst] at hu hw
  simp only at h
  subst h
  cases s
  · -- `[c, [t]]` is `[u, w]`, so `w = [t]`; and `[c', [t']]` is `[w, u]`, so `c' = w = [t]`.
    simp only [Literal.subst, encodeLiteral, Term.list_inj, List.cons.injEq, and_true] at hu hw
    exact symbol_ne_list_singleton c' (t.subst ρ) (hw.1.trans hu.2.symm)
  · -- `[[t], c]` is `[u, w]`, so `w = c`; and `[[t'], c']` is `[w, u]`, so `[t'] = w = c`.
    simp only [Literal.subst, encodeLiteral, Term.list_inj, List.cons.injEq, and_true] at hu hw
    exact symbol_ne_list_singleton c (t'.subst τ) (hu.2.trans hw.1.symm)

/-- **A bare variable is pattern-linkable with every encoded literal.** -/
theorem patternLinkable_var_encodeLiteral (x : Nat) (a : Literal Symbol) :
    PatternLinkable nil (.var x) (encodeLiteral nil a) := by
  obtain ⟨u, w, h⟩ := exists_encodeLiteral_eq (nil := nil) a
  exact ⟨fun _ => Term.list nil [w, u], Term.var, w, u, rfl, by rw [Term.subst_id, h]⟩

/-- **A two-element list is pattern-linkable**, with its reversal. In particular the term
`[c, [t]]` is pattern-linkable with the encoding `[[t], c]` of `−c(t)`: as a term item, it would be
read as the literal `+c(t)`. -/
theorem patternLinkable_list (u w : Term Symbol) :
    PatternLinkable nil (Term.list nil [u, w]) (Term.list nil [w, u]) :=
  ⟨Term.var, Term.var, u, w, Term.subst_id _, Term.subst_id _⟩

/-- **An open list is pattern-linkable.** The term `[c | x]`, a pair whose second part is a
variable, is neither a variable nor a list; yet its instance `[c, [t]]` makes it pattern-linkable
with the encoding of `−c(t)`. -/
theorem patternLinkable_open (c : Symbol) (x : Nat) (t : Term Symbol) :
    PatternLinkable nil (.pair (.symbol c) (.var x)) (encodeLiteral nil ⟨.neg, c, t⟩) :=
  ⟨fun _ => Term.list nil [Term.list nil [t]], Term.var, .symbol c, Term.list nil [t], rfl,
    Term.subst_id _⟩

end Literals

/-! ## The side condition -/

/-- The terms that have a two-element list as an instance (`twoListShaped_iff`): a variable `x`,
a two-element list `[a, b]`, and the open lists `[a | x]` and `[a, b | x]`, whose last part is a
variable `x`. -/
def TwoListShaped (nil : Symbol) : Term Symbol → Prop
  | .var _ => True
  | .pair _ (.var _) => True
  | .pair _ (.pair _ (.var _)) => True
  | .pair _ (.pair _ (.symbol c)) => c = nil
  | _ => False

/-- **The side condition** on a clause: no term item has a two-element list as an instance, that
is, no term item is a variable, a two-element list `[a, b]`, or an open list `[a | x]` or
`[a, b | x]` (`TwoListShaped`). Its literals are not constrained. Under it, no term item is
pattern-linkable with anything (`sideCondition_iff`). -/
def SideCondition (nil : Symbol) (c : Clause Symbol) : Prop :=
  ∀ t, Item.term t ∈ c → ¬ TwoListShaped nil t

section SideCondition

variable {nil : Symbol}

/-- The terms with the shapes of `TwoListShaped` are exactly those with a two-element list as an
instance. -/
theorem twoListShaped_iff {s : Term Symbol} :
    TwoListShaped nil s ↔ ∃ ρ : Nat → Term Symbol, ∃ u w, s.subst ρ = Term.list nil [u, w] := by
  constructor
  · intro h
    match s, h with
    | .var _, _ => exact ⟨fun _ => Term.list nil [.var 0, .var 1], .var 0, .var 1, rfl⟩
    | .pair a (.var _), _ =>
        exact ⟨fun _ => Term.list nil [.var 0], a.subst fun _ => Term.list nil [.var 0], .var 0,
          rfl⟩
    | .pair a (.pair b (.var _)), _ =>
        exact ⟨fun _ => .symbol nil, a.subst fun _ => .symbol nil,
          b.subst fun _ => .symbol nil, rfl⟩
    | .pair a (.pair b (.symbol c)), h =>
        simp only [TwoListShaped] at h
        subst h
        exact ⟨Term.var, a, b, by simp [Term.subst_id]⟩
  · rintro ⟨ρ, u, w, h⟩
    match s, h with
    | .var _, _ => trivial
    | .symbol _, h => simp at h
    | .pair _ (.var _), _ => trivial
    | .pair _ (.symbol _), h => simp at h
    | .pair _ (.pair _ (.var _)), _ => trivial
    | .pair _ (.pair _ (.symbol c)), h =>
        simp only [Term.subst_pair, Term.subst_symbol, Term.list_cons, Term.list_nil,
          Term.pair.injEq, Term.symbol.injEq] at h
        exact h.2.2
    | .pair _ (.pair _ (.pair _ _)), h => simp at h

/-- A term is pattern-linkable with some term exactly when it has a two-element list as an
instance. -/
theorem exists_patternLinkable_iff {s : Term Symbol} :
    (∃ s', PatternLinkable nil s s') ↔ TwoListShaped nil s := by
  rw [twoListShaped_iff]
  constructor
  · rintro ⟨s', ρ, τ, u, w, h, -⟩
    exact ⟨ρ, u, w, h⟩
  · rintro ⟨ρ, u, w, h⟩
    exact ⟨Term.list nil [w, u], ρ, Term.var, u, w, h, Term.subst_id _⟩

/-- **The side condition is exactly what makes term items unlinkable**: a clause satisfies it
exactly when none of its term items is pattern-linkable with any term, on either side. -/
theorem sideCondition_iff {c : Clause Symbol} :
    SideCondition nil c ↔
      ∀ t, Item.term t ∈ c → ∀ s, ¬ PatternLinkable nil t s ∧ ¬ PatternLinkable nil s t := by
  constructor
  · intro h t ht s
    have hn := h t ht
    rw [← exists_patternLinkable_iff] at hn
    exact ⟨fun hl => hn ⟨s, hl⟩, fun hl => hn ⟨s, hl.symm⟩⟩
  · intro h t ht hshape
    obtain ⟨s, hl⟩ := exists_patternLinkable_iff.mpr hshape
    exact (h t ht s).1 hl

/-- The encoding of a literal is a two-element list, so a term item equal to it breaks the side
condition. -/
theorem twoListShaped_encodeLiteral (a : Literal Symbol) :
    TwoListShaped nil (encodeLiteral nil a) := by
  obtain ⟨u, w, h⟩ := exists_encodeLiteral_eq (nil := nil) a
  exact twoListShaped_iff.mpr ⟨Term.var, u, w, by rw [Term.subst_id, h]⟩

/-- A one-element list `[t]` has no two-element list as an instance: a term item `[t]` meets the
side condition. -/
theorem not_twoListShaped_list_singleton (t : Term Symbol) :
    ¬ TwoListShaped nil (Term.list nil [t]) := by
  simp [TwoListShaped]

end SideCondition

end ListEncoding

end Examples

end TranscendentalSyntax
