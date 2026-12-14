import TranscendentalSyntax.Execution.CyclicWord

/-!
# Depth truncation of cyclic words

The depth budget of a variable is the remaining height at its occurrence.
Using the same budget on both sides of a rule expresses the depth-balance
condition. Truncation commutes with instantiation of a budgeted term.
This proves word preservation before any counting of finite states.
-/

namespace TranscendentalSyntax
namespace CyclicWord
namespace Truncation

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- Cut pairs at height zero, ground remaining variables, and map symbols
into the chosen alphabet. -/
def cut (f : Symbol → Symbol) (c : Symbol) (h : Nat) : Term Symbol → Term Symbol
  | .var _ => .symbol c
  | .symbol a => .symbol (f a)
  | .pair l r =>
    match h with
    | 0 => .symbol c
    | h + 1 => .pair (cut f c h l) (cut f c h r)

/-- A term with a common remaining-height budget for each variable.
Every explicit symbol must be fixed by the alphabet map. -/
inductive Fits (f : Symbol → Symbol) (b : Nat → Nat) : Nat → Term Symbol → Prop
  | var (x : Nat) : Fits f b (b x) (.var x)
  | symbol (h : Nat) (a : Symbol) (ha : f a = a) : Fits f b h (.symbol a)
  | pair {h : Nat} {l r : Term Symbol} :
      Fits f b h l → Fits f b h r → Fits f b (h + 1) (.pair l r)

/-- Ground terms over the allowed alphabet of height at most h. -/
inductive BoundedGround (S : Symbol → Prop) : Nat → Term Symbol → Prop
  | symbol (h : Nat) (a : Symbol) (ha : S a) : BoundedGround S h (.symbol a)
  | pair {h : Nat} {l r : Term Symbol} :
      BoundedGround S h l → BoundedGround S h r →
      BoundedGround S (h + 1) (.pair l r)

theorem cut_bounded (f : Symbol → Symbol) (c : Symbol) (S : Symbol → Prop)
    (hc : S c) (hf : ∀ a, S (f a)) (h : Nat) (t : Term Symbol) :
    BoundedGround S h (cut f c h t) := by
  induction t generalizing h with
  | var x => simpa only [cut] using (BoundedGround.symbol h c hc)
  | symbol a => simpa only [cut] using (BoundedGround.symbol h (f a) (hf a))
  | pair l r ihl ihr =>
    cases h with
    | zero => exact .symbol 0 c hc
    | succ h => exact .pair (ihl h) (ihr h)

/-- Truncation commutes with instantiation if each occurrence of a
variable uses its assigned remaining-height budget. -/
theorem cut_subst (f : Symbol → Symbol) (c : Symbol) (b : Nat → Nat)
    (σ : Nat → Term Symbol) {h : Nat} {t : Term Symbol}
    (ht : Fits f b h t) :
    cut f c h (t.subst σ) = t.subst (fun x => cut f c (b x) (σ x)) := by
  induction ht with
  | var x => rfl
  | symbol h a ha => simp [cut, ha]
  | pair hl hr ihl ihr => simp only [Term.subst_pair, cut, ihl, ihr]

/-- Each occurrence receives a new local substitution, using the budget
of its own indexed source rule. -/
def clipped (f : Symbol → Symbol) (c : Symbol) (b : ι → Nat → Nat)
    (w : List ι) (σ : Nat → Nat → Term Symbol) (j x : Nat) : Term Symbol :=
  match w[j]? with
  | some i => cut f c (b i x) (σ j x)
  | none => .symbol c

theorem clipped_subst (f : Symbol → Symbol) (c : Symbol) (b : ι → Nat → Nat)
    (w : List ι) (σ : Nat → Nat → Term Symbol) {j : Nat} {i : ι}
    (hi : w[j]? = some i) {h : Nat} {t : Term Symbol} (ht : Fits f (b i) h t) :
    t.subst (clipped f c b w σ j) = cut f c h (t.subst (σ j)) := by
  rw [cut_subst f c (b i) (σ j) ht]
  apply congrArg (fun ρ => t.subst ρ)
  funext x
  simp [clipped, hi]

/-- Every solvable word retains a local solution whose instantiated
inputs and outputs are ground, have height at most H, and use only
the allowed symbols. Repeated variables are permitted when all their
occurrences have the same budget on both sides. -/
theorem localSolves_iff_bounded (R : ι → Term Symbol × Term Symbol)
    (w : List ι) (H : Nat) (f : Symbol → Symbol) (c : Symbol)
    (S : Symbol → Prop) (hc : S c) (hf : ∀ a, S (f a))
    (b : ι → Nat → Nat)
    (hfit : ∀ i, Fits f (b i) H (R i).1 ∧ Fits f (b i) H (R i).2) :
    (∃ σ, LocalSolves R w σ) ↔
      ∃ τ, LocalSolves R w τ ∧
        ∀ j i, w[j]? = some i →
          BoundedGround S H ((R i).1.subst (τ j)) ∧
          BoundedGround S H ((R i).2.subst (τ j)) := by
  constructor
  · rintro ⟨σ, hs⟩
    refine ⟨clipped f c b w σ, ?_, ?_⟩
    · intro j hj i k hi hk
      rw [clipped_subst f c b w σ hi (hfit i).2,
        clipped_subst f c b w σ hk (hfit k).1]
      exact congrArg (cut f c H) (hs j hj i k hi hk)
    · intro j i hi
      constructor
      · rw [clipped_subst f c b w σ hi (hfit i).1]
        exact cut_bounded f c S hc hf H _
      · rw [clipped_subst f c b w σ hi (hfit i).2]
        exact cut_bounded f c S hc hf H _
  · rintro ⟨τ, ht, _⟩
    exact ⟨τ, ht⟩

end Truncation
end CyclicWord
end TranscendentalSyntax
