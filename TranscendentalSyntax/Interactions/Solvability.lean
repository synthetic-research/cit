import TranscendentalSyntax.Interactions.Interaction
import TranscendentalSyntax.Terms.TotalExecutableUnifier

/-!
# Solvability and resolvents

Each link of an interaction gives an equation between the arguments of the two
literals it joins, with instance `n`'s variables renamed by `slot n`. An
interaction is *solvable* when its equations have a common unifier; the
certified unifier then returns a principal one.

The *resolvent* of a solvable interaction is the list of its unlinked items, by
instance and then by position, renamed by their instance and with the principal
unifier applied. In ES2022 this is correctness and actualisation (Definition
2.23). The resolvent depends on the order of the instances: isomorphic
interactions have resolvents that agree up to permutation and renaming.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

open FiniteUnification

variable {ι : Type u} {Symbol : Type v}

/-- The argument of the literal at an occurrence, renamed by its instance. -/
def argument (P : ι → Clause Symbol) (δ : Interaction ι) (o : Occurrence) :
    Option (Term Symbol) :=
  (δ.literal P o).map fun a => a.arg.rename (slot o.inst)

/-- The equations of an interaction, one per link whose ends hold literals. -/
def equations (P : ι → Clause Symbol) (δ : Interaction ι) : List (Equation Symbol) :=
  δ.links.filterMap fun l =>
    match δ.argument P l.1, δ.argument P l.2 with
    | some s, some t => some (s, t)
    | _, _ => none

/-- An interaction is solvable when its equations have a common unifier. -/
def Solvable (P : ι → Clause Symbol) (δ : Interaction ι) : Prop :=
  ∃ ρ : Nat → Term Symbol, Solves (δ.equations P) ρ

/-- Extract the substitution from the certified solver, forgetting the
certificate. Naming this function allows congruence on equation lists
without rewriting underneath a dependent match. -/
abbrev unifierOfEquations [DecidableEq Symbol] (E : List (Equation Symbol)) :
    Option (Nat → Term Symbol) :=
  match TotalExecutableUnifier.solve E with
  | .solved μ _ => some μ
  | .impossible _ => none

/-- The principal unifier of an interaction's equations, if they have a unifier,
computed by the certified unifier. -/
def unifier [DecidableEq Symbol] (P : ι → Clause Symbol) (δ : Interaction ι) :
    Option (Nat → Term Symbol) :=
  unifierOfEquations (δ.equations P)

theorem unifier_principal [DecidableEq Symbol] {P : ι → Clause Symbol}
    {δ : Interaction ι} {μ : Nat → Term Symbol} (h : δ.unifier P = some μ) :
    Principal (δ.equations P) μ := by
  unfold unifier unifierOfEquations at h
  split at h
  · rename_i ν d _
    cases h
    exact d.principal
  · cases h

theorem solvable_iff_unifier [DecidableEq Symbol] {P : ι → Clause Symbol}
    {δ : Interaction ι} : δ.Solvable P ↔ ∃ μ, δ.unifier P = some μ := by
  constructor
  · rintro ⟨ρ, hρ⟩
    unfold unifier unifierOfEquations
    split
    · exact ⟨_, rfl⟩
    · rename_i r _
      exact absurd hρ (r ρ)
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, (unifier_principal hμ).1⟩

/-- The resolvent with a given substitution: the unlinked items, by instance and then
by position, renamed by their instance, with the substitution applied. -/
def resolventWith (P : ι → Clause Symbol) (δ : Interaction ι)
    (μ : Nat → Term Symbol) : Clause Symbol :=
  (δ.unlinked P).filterMap fun o =>
    (δ.item P o).map fun x => (x.rename (slot o.inst)).subst μ

/-- The resolvent: the resolvent with the principal unifier. For an interaction that
is not solvable it is a placeholder, with the identity substitution. -/
def resolvent [DecidableEq Symbol] (P : ι → Clause Symbol) (δ : Interaction ι) :
    Clause Symbol :=
  δ.resolventWith P ((δ.unifier P).getD Term.var)

end Interaction

end TranscendentalSyntax
