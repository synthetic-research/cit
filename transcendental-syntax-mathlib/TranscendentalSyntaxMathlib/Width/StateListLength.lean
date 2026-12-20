import TranscendentalSyntaxMathlib.Width.WordStates

/-!
# The length of the state cover, by the recurrence of the enumeration

The decision of (H) in Theorem "Shift-graded clauses"(1) (RES-139, being placed in Paper IV
(Resources) Section 7.9, the clause "(H) is decidable") bounds the number `ν` of the theorem, the
number of the state triples up to renaming, by the length of the explicit cover `stateList`
(`Width/WordStates.lean`). That length is computed here without building the cover:

* **The enumeration** (`enumerateLength`, `length_enumerate`): the core's enumeration of the terms
  of height at most `h` over `s` symbols and `N` variables has `L_0 = N + s` entries and
  `L_(h+1) = N + s + L_h²`, the recurrence of its definition.
* **The cover** (`stateListLength`, `length_stateList`): `stateList h S idx` has
  `L_h · 2^(2^(h+1)) · |idx|` entries, with `N = 2^(h+1)` variables, one entry for each term, list
  of variables less than `2^(h+1)` and index.

So the computable bound `decisionHeight` of `Width/ShiftGradedDecision.lean` reads the length off
the recurrence, with the same value (`wordHeightBound_eq_length`, `decisionHeight_eq_length`).

Uses, from the core: `ResourceAlphabet.leaves`, `ResourceAlphabet.enumerate`. From Lean's library
and Mathlib: `List.flatMap_cons`, `List.length_cons`, `List.length_append`, `List.length_map`,
`List.length_range`, `List.length_sublists`. From this package: `Width/WordStates.lean`
(`stateList`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourceAlphabet

universe u v
variable {Symbol : Type u} {ι : Type v}

/-- A list of lists that all have the length `n` flattens to `n` times its length. -/
theorem length_flatMap_of_length_eq {α β : Type*} (f : α → List β) (n : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = n) → (l.flatMap f).length = l.length * n
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      length_flatMap_of_length_eq f n l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'),
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The leaves of the enumeration are the `N` variables and the symbols of `S`. -/
theorem length_leaves (S : List Symbol) (N : Nat) : (leaves S N).length = N + S.length := by
  simp [leaves]

/-- **The length of the enumeration, by its recurrence**: `N + s` terms of height `0`, and
`N + s + L²` of height at most `h + 1`, where `L` is the number of height at most `h`. -/
def enumerateLength (s N : Nat) : Nat → Nat
  | 0 => N + s
  | h + 1 => N + s + enumerateLength s N h * enumerateLength s N h

/-- **The recurrence counts the enumeration**: the core's enumeration of the terms of height at
most `h` over the symbols `S` and `N` variables has `enumerateLength |S| N h` entries. -/
theorem length_enumerate (S : List Symbol) (N : Nat) :
    ∀ h, (enumerate S N h).length = enumerateLength S.length N h
  | 0 => length_leaves S N
  | h + 1 => by
    rw [enumerate, List.length_append, length_leaves,
      length_flatMap_of_length_eq _ (enumerate S N h).length _ fun _ _ => List.length_map _,
      length_enumerate S N h]
    rfl

/-- **The length of the state cover, by the recurrence**: one entry for each term of height at
most `h` over `s` symbols and `2^(h+1)` variables, each of the `2^(2^(h+1))` lists of variables
less than `2^(h+1)`, and each of `n` indices. -/
def stateListLength (h s n : Nat) : Nat :=
  enumerateLength s (2 ^ (h + 1)) h * (2 ^ (2 ^ (h + 1)) * n)

/-- **The recurrence gives the length of the explicit cover**: `stateList h S idx` has
`stateListLength h |S| |idx|` entries, so its length is computed without building it. -/
theorem length_stateList (h : Nat) (S : List Symbol) (idx : List ι) :
    (stateList h S idx).length = stateListLength h S.length idx.length := by
  unfold stateList stateListLength
  rw [length_flatMap_of_length_eq _ (2 ^ (2 ^ (h + 1)) * idx.length) _ fun _ _ => ?_,
    length_enumerate]
  rw [length_flatMap_of_length_eq _ idx.length _ fun _ _ => List.length_map _,
    List.length_sublists, List.length_range]

end GradedFlows
end Contraction
