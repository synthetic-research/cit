import TranscendentalSyntax.Terms.Unification.PrincipalUnifier

/-!
# Study 21 — Principality of finite first-order equation derivations

The existing PrincipalUnifier module verifies one equation `X = t`.
This module lifts the algebra to *finite lists* of equations and proves
principal-unifier preservation for the standard first-order rules:
identity deletion, orientation, pair decomposition, and occurs-checked
variable elimination.

A `Derivation` is a proof-bearing, successful finite sequence of such
rules. Its result is proved most general among **all** solutions of its
input equation list. This module does not yet prove that a procedure
finds a derivation or diagnoses all unsatisfiable inputs.
-/

namespace TranscendentalSyntax
namespace FiniteUnification

universe u
variable {Symbol : Type u}

abbrev Equation (Symbol : Type u) := Term Symbol × Term Symbol

/-- One global substitution simultaneously satisfies every equation. -/
def Solves (eqs : List (Equation Symbol))
    (ρ : Nat → Term Symbol) : Prop :=
  ∀ e ∈ eqs, Term.subst ρ e.1 = Term.subst ρ e.2

/-- `ρ` is an instance of `μ`, with a *single global* factor substitution. -/
def FactorsThrough (ρ μ : Nat → Term Symbol) : Prop :=
  ∃ θ : Nat → Term Symbol,
    ∀ x, ρ x = Term.subst θ (μ x)

/-- A most-general unifier for a finite system: sound and universally
    factorizing, not just one satisfying assignment. -/
def Principal (eqs : List (Equation Symbol))
    (μ : Nat → Term Symbol) : Prop :=
  Solves eqs μ ∧
    ∀ ρ : Nat → Term Symbol, Solves eqs ρ → FactorsThrough ρ μ

/-- Apply a substitution and then another; composition is in this order. -/
def compose (μ ν : Nat → Term Symbol) : Nat → Term Symbol :=
  fun x => Term.subst ν (μ x)

/-- Apply a substitution to both sides of a finite system. -/
def transform (μ : Nat → Term Symbol)
    (eqs : List (Equation Symbol)) : List (Equation Symbol) :=
  eqs.map (fun e => (Term.subst μ e.1, Term.subst μ e.2))

theorem solves_cons_iff (a b : Term Symbol)
    (eqs : List (Equation Symbol)) (ρ : Nat → Term Symbol) :
    Solves ((a,b)::eqs) ρ ↔
      Term.subst ρ a = Term.subst ρ b ∧ Solves eqs ρ := by
  constructor
  · intro h
    refine ⟨h (a,b) (by simp), ?_⟩
    intro e he
    exact h e (by simp [he])
  · rintro ⟨hab, ht⟩ e he
    rcases List.mem_cons.mp he with heq | heq
    · subst e
      exact hab
    · exact ht e heq

/-- Pointwise equal substitutions agree on all finite equations. -/
theorem solves_congr (eqs : List (Equation Symbol))
    {ρ σ : Nat → Term Symbol} (h : ∀ x, ρ x = σ x) :
    Solves eqs ρ ↔ Solves eqs σ := by
  have heq : ρ = σ := funext h
  cases heq
  rfl

/-- Solving transformed equations under `ν` is solving the original
    equations under the composite substitution. -/
theorem solves_transform_iff (eqs : List (Equation Symbol))
    (μ ν : Nat → Term Symbol) :
    Solves (transform μ eqs) ν ↔ Solves eqs (compose μ ν) := by
  constructor
  · intro h e he
    have hm : (Term.subst μ e.1, Term.subst μ e.2) ∈
        transform μ eqs := by
      exact List.mem_map.mpr ⟨e,he,rfl⟩
    have hh := h _ hm
    rw [Term.subst_comp, Term.subst_comp] at hh
    exact hh
  · intro h e he
    obtain ⟨original, ho, heq⟩ :=
      List.mem_map.mp (show e ∈ eqs.map
        (fun q => (Term.subst μ q.1,Term.subst μ q.2)) from he)
    subst e
    have hh := h original ho
    change Term.subst ν (Term.subst μ original.1) =
      Term.subst ν (Term.subst μ original.2)
    rw [Term.subst_comp, Term.subst_comp]
    exact hh

theorem principal_empty :
    Principal ([] : List (Equation Symbol)) Term.var := by
  constructor
  · intro e he
    cases he
  · intro ρ _
    refine ⟨ρ, ?_⟩
    intro x
    rfl

theorem principal_reflexive (t : Term Symbol)
    (eqs : List (Equation Symbol)) (μ : Nat → Term Symbol)
    (h : Principal eqs μ) :
    Principal ((t,t)::eqs) μ := by
  constructor
  · exact (solves_cons_iff t t eqs μ).mpr ⟨rfl,h.1⟩
  · intro ρ hρ
    exact h.2 ρ ((solves_cons_iff t t eqs ρ).mp hρ).2

theorem solves_flip_iff (t : Term Symbol) (x : Nat)
    (eqs : List (Equation Symbol)) (ρ : Nat → Term Symbol) :
    Solves ((t,Term.var x)::eqs) ρ ↔
      Solves ((Term.var x,t)::eqs) ρ := by
  rw [solves_cons_iff, solves_cons_iff]
  constructor
  · rintro ⟨h,ht⟩
    exact ⟨h.symm,ht⟩
  · rintro ⟨h,ht⟩
    exact ⟨h.symm,ht⟩

theorem principal_flip (t : Term Symbol) (x : Nat)
    (eqs : List (Equation Symbol)) (μ : Nat → Term Symbol)
    (h : Principal ((Term.var x,t)::eqs) μ) :
    Principal ((t,Term.var x)::eqs) μ := by
  constructor
  · exact (solves_flip_iff t x eqs μ).mpr h.1
  · intro ρ hρ
    exact h.2 ρ ((solves_flip_iff t x eqs ρ).mp hρ)

theorem solves_pair_iff (a b c d : Term Symbol)
    (eqs : List (Equation Symbol)) (ρ : Nat → Term Symbol) :
    Solves ((Term.pair a b,Term.pair c d)::eqs) ρ ↔
      Solves ((a,c)::(b,d)::eqs) ρ := by
  constructor
  · intro h
    obtain ⟨hpair, htail⟩ :=
      (solves_cons_iff _ _ eqs ρ).mp h
    have hterms : Term.pair (Term.subst ρ a) (Term.subst ρ b) =
        Term.pair (Term.subst ρ c) (Term.subst ρ d) := by
      simpa using hpair
    have hac : Term.subst ρ a = Term.subst ρ c := by
      injection hterms with hleft hright
    have hbd : Term.subst ρ b = Term.subst ρ d := by
      injection hterms with hleft hright
    exact (solves_cons_iff _ _ _ ρ).mpr
      ⟨hac,(solves_cons_iff _ _ _ ρ).mpr ⟨hbd,htail⟩⟩
  · intro h
    obtain ⟨hac, hrest⟩ :=
      (solves_cons_iff a c _ ρ).mp h
    obtain ⟨hbd, htail⟩ :=
      (solves_cons_iff b d eqs ρ).mp hrest
    apply (solves_cons_iff _ _ eqs ρ).mpr
    refine ⟨?_,htail⟩
    simp [Term.subst_pair, hac, hbd]

theorem principal_pair (a b c d : Term Symbol)
    (eqs : List (Equation Symbol)) (μ : Nat → Term Symbol)
    (h : Principal ((a,c)::(b,d)::eqs) μ) :
    Principal ((Term.pair a b,Term.pair c d)::eqs) μ := by
  constructor
  · exact (solves_pair_iff a b c d eqs μ).mpr h.1
  · intro ρ hρ
    exact h.2 ρ ((solves_pair_iff a b c d eqs ρ).mp hρ)

/-- Every solution of the pivot equation is a postinstance of its
    elementary substitution, with factor **equal to that solution**. -/
theorem pivot_factor (x : Nat) (rhs : Term Symbol)
    (ρ : Nat → Term Symbol)
    (h : ρ x = Term.subst ρ rhs) :
    ∀ y, ρ y = Term.subst ρ (Term.single x rhs y) := by
  intro y
  by_cases hy : y = x
  · subst y
    simpa using h
  · simp [Term.single_other x y rhs hy]

/-- The induction step of finite principal unification:
    solve an acyclic pivot `x = rhs`, transform every remaining equation,
    then compose its principal unifier with the pivot substitution. -/
theorem principal_eliminate (x : Nat) (rhs : Term Symbol)
    (eqs : List (Equation Symbol)) (ν : Nat → Term Symbol)
    (hAbsent : Term.Absent x rhs)
    (hν : Principal (transform (Term.single x rhs) eqs) ν) :
    Principal ((Term.var x,rhs)::eqs)
      (compose (Term.single x rhs) ν) := by
  let step : Nat → Term Symbol := Term.single x rhs
  let μ : Nat → Term Symbol := compose step ν
  have hpivot : Solves [(Term.var x,rhs)] μ := by
    apply (solves_cons_iff _ _ [] μ).mpr
    constructor
    · change Term.subst ν (step x) =
        Term.subst (compose step ν) rhs
      calc
        Term.subst ν (step x) =
            Term.subst ν (Term.subst step rhs) :=
          congrArg (Term.subst ν) (Term.single_unifies x rhs hAbsent)
        _ = Term.subst (compose step ν) rhs :=
          Term.subst_comp step ν rhs
    · intro e he
      cases he
  have hrest : Solves eqs μ :=
    (solves_transform_iff eqs step ν).mp hν.1
  constructor
  · exact (solves_cons_iff _ _ eqs μ).mpr
      ⟨((solves_cons_iff _ _ [] μ).mp hpivot).1,hrest⟩
  · intro ρ hρ
    obtain ⟨hhead, htail⟩ :=
      (solves_cons_iff _ _ eqs ρ).mp hρ
    have hEq : ρ x = Term.subst ρ rhs := by
      simpa using hhead
    have hfactor : ∀ y, ρ y = compose step ρ y :=
      pivot_factor x rhs ρ hEq
    have hrestρ : Solves eqs (compose step ρ) :=
      (solves_congr eqs hfactor).mp htail
    have htransρ : Solves (transform step eqs) ρ :=
      (solves_transform_iff eqs step ρ).mpr hrestρ
    obtain ⟨θ,hθ⟩ := hν.2 ρ htransρ
    refine ⟨θ, ?_⟩
    intro y
    calc
      ρ y = Term.subst ρ (step y) := pivot_factor x rhs ρ hEq y
      _ = Term.subst (fun z => Term.subst θ (ν z)) (step y) := by
        have hfun : ρ = fun z => Term.subst θ (ν z) := funext hθ
        rw [hfun]
      _ = Term.subst θ (μ y) := by
        exact (Term.subst_comp ν θ (step y)).symm

/-- A successful finite unification derivation, built from structural
    rules. Only the variable-elimination rule needs an occurs check. -/
inductive Derivation : List (Equation Symbol) →
    (Nat → Term Symbol) → Prop where
  | empty : Derivation [] Term.var
  | reflexive (t : Term Symbol) {eqs μ}
      (rest : Derivation eqs μ) :
      Derivation ((t,t)::eqs) μ
  | orient (t : Term Symbol) (x : Nat) {eqs μ}
      (rest : Derivation ((Term.var x,t)::eqs) μ) :
      Derivation ((t,Term.var x)::eqs) μ
  | pair (a b c d : Term Symbol) {eqs μ}
      (rest : Derivation ((a,c)::(b,d)::eqs) μ) :
      Derivation ((Term.pair a b,Term.pair c d)::eqs) μ
  | eliminate (x : Nat) (rhs : Term Symbol) {eqs ν}
      (absent : Term.Absent x rhs)
      (rest : Derivation (transform (Term.single x rhs) eqs) ν) :
      Derivation ((Term.var x,rhs)::eqs)
        (compose (Term.single x rhs) ν)

/-- Universal soundness and most-generality of every successful finite
    equation-system derivation. No assumption that the system was already
    jointly correct is made. -/
theorem Derivation.principal {eqs : List (Equation Symbol)}
    {μ : Nat → Term Symbol} (h : Derivation eqs μ) :
    Principal eqs μ := by
  induction h with
  | empty => exact principal_empty
  | reflexive t rest ih =>
      exact principal_reflexive t _ _ ih
  | orient t x rest ih =>
      exact principal_flip t x _ _ ih
  | pair a b c d rest ih =>
      exact principal_pair a b c d _ _ ih
  | eliminate x rhs habsent rest ih =>
      exact principal_eliminate x rhs _ _ habsent ih

end FiniteUnification
end TranscendentalSyntax
