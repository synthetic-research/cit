import TranscendentalSyntax.Terms.Unification.FiniteUnification
import TranscendentalSyntax.Terms.Symbols

/-!
# Principal solutions cannot invent constants

A projection of non-source constants to a fixed source constant
preserves the original equations. By principality this projected
solution is an instance of the original solution. Since substitution
cannot change a constant, every constant of every principal image
must already belong to the allowed list.
-/
namespace TranscendentalSyntax
namespace ResourceAlphabet

open GroundBasis FiniteUnification
universe v
variable {Symbol : Type v}

def Over (S : List Symbol) (t : Term Symbol) : Prop := ∀ a ∈ symbols t, a ∈ S

def project [DecidableEq Symbol] (S : List Symbol) (c : Symbol) : Term Symbol → Term Symbol
  | .var x => .var x
  | .symbol a => .symbol (if a ∈ S then a else c)
  | .pair a b => .pair (project S c a) (project S c b)

theorem project_subst [DecidableEq Symbol] (S : List Symbol) (c : Symbol)
    (t : Term Symbol) (ρ : Nat → Term Symbol) (h : Over S t) :
    project S c (t.subst ρ) = t.subst (fun x => project S c (ρ x)) := by
  induction t with
  | var x => rfl
  | symbol a =>
    have ha := h a (by simp [symbols])
    simp [project,ha]
  | pair a b ih₁ ih₂ =>
    simp only [Term.subst_pair,project]
    rw [ih₁ (fun z hz => h z (List.mem_append_left _ hz)),
      ih₂ (fun z hz => h z (List.mem_append_right _ hz))]

theorem project_instance [DecidableEq Symbol] (S : List Symbol) (c : Symbol)
    (hc : c ∈ S) (t : Term Symbol) (ρ : Nat → Term Symbol)
    (h : t.subst ρ = project S c t) : Over S t := by
  induction t with
  | var x => intro a ha; cases ha
  | symbol a =>
    have he := Term.symbol.inj h
    intro b hb
    have hb' : b = a := List.mem_singleton.mp hb
    subst b
    by_cases ha : a ∈ S
    · exact ha
    · change a = (if a ∈ S then a else c) at he
      rw [ite_eq_right ha] at he
      rwa [he]
  | pair a b ih₁ ih₂ =>
    have he := Term.pair.inj h
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ih₁ he.1 z hz
    · exact ih₂ he.2 z hz

theorem principal_over (S : List Symbol) (c : Symbol) (hc : c ∈ S)
    (eqs : List (Equation Symbol)) (μ : Nat → Term Symbol)
    (hm : Principal eqs μ) (he : ∀ e ∈ eqs, Over S e.1 ∧ Over S e.2) (t : Term Symbol)
    (ht : Over S t) : Over S (t.subst μ) := by
  classical
  let ν := fun x => project S c (μ x)
  have hs : Solves eqs ν := by
    intro e h
    change e.1.subst ν = e.2.subst ν
    rw [← project_subst S c e.1 μ (he e h).1,← project_subst S c e.2 μ (he e h).2,
      hm.1 e h]
  obtain ⟨θ,hθ⟩ := hm.2 ν hs
  apply project_instance S c hc (t.subst μ) θ
  rw [project_subst S c t μ ht,Term.subst_comp]
  exact congrArg (fun σ => t.subst σ) (funext fun x => (hθ x).symm)

end ResourceAlphabet
end TranscendentalSyntax
