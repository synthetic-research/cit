import TranscendentalSyntax.Terms.Term

/-!
# Unary-counter root patterns

A counter rule removes a fixed number of copies of a distinguished
constructor and inserts a fixed number, preserving the same tail variable.

This file isolates the term-level path lemma: a word of rules has a closed
path exactly when its charge is zero (`closed_iff_charge_zero`). It does not
identify finite-control words with accepted interactions; that bridge needs
the classification of cyclic interactions in
`TranscendentalSyntax.Execution.CyclicWord`, and is not made here.
-/

namespace TranscendentalSyntax
namespace UnaryCounter

universe u
variable {Symbol : Type u}

/-- A root pattern with one preserved tail. -/
structure Rule where
  pop : Nat
  push : Nat
  deriving DecidableEq, Repr

/-- Prepend copies of the distinguished constructor. -/
def wrap (c : Symbol) : Nat → Term Symbol → Term Symbol
  | 0, t => t
  | n + 1, t => .pair (.symbol c) (wrap c n t)

theorem wrap_add (c : Symbol) (a b : Nat) (t : Term Symbol) :
    wrap c (a + b) t = wrap c a (wrap c b t) := by
  induction a with
  | zero => simp [wrap]
  | succ a ih => simp [Nat.succ_add, wrap, ih]

@[simp] theorem subst_wrap (c : Symbol) (n : Nat) (t : Term Symbol)
    (σ : Nat → Term Symbol) :
    (wrap c n t).subst σ = wrap c n (t.subst σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wrap, ih]

/-- The actual input and output terms of a counter rule. -/
def patterns (c : Symbol) (e : Rule) : Term Symbol × Term Symbol :=
  (wrap c e.pop (.var 0), wrap c e.push (.var 0))

/-- A simultaneous instantiation of the two root patterns is exactly
one common tail with the two prescribed prefixes. -/
theorem instantiated_iff (c : Symbol) (e : Rule) (x y : Term Symbol) :
    (∃ σ : Nat → Term Symbol,
      (patterns c e).1.subst σ = x ∧ (patterns c e).2.subst σ = y) ↔
    (∃ t : Term Symbol, x = wrap c e.pop t ∧ y = wrap c e.push t) := by
  constructor
  · rintro ⟨σ, hx, hy⟩
    exact ⟨σ 0, by simpa [patterns] using hx.symm,
      by simpa [patterns] using hy.symm⟩
  · rintro ⟨t, hx, hy⟩
    exact ⟨fun _ => t, by simpa [patterns] using hx.symm,
      by simpa [patterns] using hy.symm⟩

/-- Right-spine height is defined even on terms with variables,
wrong constructor symbols or arbitrary left subtrees. -/
def height : Term Symbol → Nat
  | .var _ => 0
  | .symbol _ => 0
  | .pair _ r => height r + 1

@[simp] theorem height_wrap (c : Symbol) (n : Nat) (t : Term Symbol) :
    height (wrap c n t) = height t + n := by
  induction n with
  | zero => simp [wrap]
  | succ n ih => simp [wrap, height, ih, Nat.add_assoc]

/-- The signed displacement, not the number of source instances. -/
def Rule.displacement (e : Rule) : Int :=
  (e.push : Int) - (e.pop : Int)

def charge : List Rule → Int
  | [] => 0
  | e :: w => e.displacement + charge w

/-- A sufficient initial depth; not asserted to be minimal. -/
def budget : List Rule → Nat
  | [] => 0
  | e :: w => e.pop + budget w

/-- A term-level path. Each occurrence has its own existential tail;
the shared endpoints impose the required local link equations. -/
def Follows (c : Symbol) : List Rule → Term Symbol → Term Symbol → Prop
  | [], x, y => x = y
  | e :: w, x, y =>
      ∃ t : Term Symbol, x = wrap c e.pop t ∧ Follows c w (wrap c e.push t) y

/-- Telescoping height: valid for arbitrary finite terms, not only
well-formed unary numerals. -/
theorem follows_charge (c : Symbol) (w : List Rule) (x y : Term Symbol)
    (h : Follows c w x y) :
    (height y : Int) = (height x : Int) + charge w := by
  induction w generalizing x y with
  | nil =>
    change x = y at h
    subst y
    simp [charge]
  | cons e w ih =>
    change ∃ t : Term Symbol,
      x = wrap c e.pop t ∧ Follows c w (wrap c e.push t) y at h
    obtain ⟨t, hx, ht⟩ := h
    subst x
    have hh := ih _ _ ht
    rw [height_wrap] at hh
    rw [height_wrap]
    simp only [charge, Rule.displacement]
    omega

/-- A sufficiently deep numeral realizes the whole word, and the
final depth is the initial depth plus the signed charge. -/
theorem follows_of_budget (c base : Symbol) (w : List Rule) (h : Nat)
    (hs : budget w ≤ h) :
    ∃ k : Nat, Follows c w (wrap c h (.symbol base)) (wrap c k (.symbol base)) ∧
      (k : Int) = (h : Int) + charge w := by
  induction w generalizing h with
  | nil =>
    exact ⟨h, rfl, by simp [charge]⟩
  | cons e w ih =>
    change e.pop + budget w ≤ h at hs
    let h' := h - e.pop + e.push
    have hgood : budget w ≤ h' := by
      dsimp [h']
      omega
    obtain ⟨k, hk, he⟩ := ih h' hgood
    refine ⟨k, ?_, ?_⟩
    · change ∃ t : Term Symbol, wrap c h (.symbol base) = wrap c e.pop t ∧
        Follows c w (wrap c e.push t) (wrap c k (.symbol base))
      refine ⟨wrap c (h - e.pop) (.symbol base), ?_, ?_⟩
      · have hpop : e.pop + (h - e.pop) = h := by omega
        rw [← wrap_add, hpop]
      · have hpush : e.push + (h - e.pop) = h' := by
          dsimp [h']
          omega
        rw [← wrap_add, hpush]
        exact hk
    · simp only [charge, Rule.displacement]
      dsimp [h'] at he
      omega

/-- The closed-path test, including the empty word. The converse
constructs a ground numeral; it does not count possible tail choices. -/
theorem closed_iff_charge_zero (c base : Symbol) (w : List Rule) :
    (∃ x : Term Symbol, Follows c w x x) ↔ charge w = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have hh := follows_charge c w x x hx
    omega
  · intro hz
    obtain ⟨k, hk, he⟩ := follows_of_budget c base w (budget w) (Nat.le_refl _)
    have heq : k = budget w := by omega
    subst k
    exact ⟨_, hk⟩

end UnaryCounter
end TranscendentalSyntax
