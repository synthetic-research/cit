import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Isomorphism

/-!
# Execution

The *execution* of a family of clauses on the symbols `A`, with a completion, is
the collection of its accepted interactions up to isomorphism, each class with the
resolvent of a representative. It is not a list of resolvents: two classes with
equal resolvents stay two, because ES2022's tests count classes.

Families and executions may be infinite, but every interaction is finite: the
execution is a quotient of a type of interactions, and no infinite list is formed.
The observations used by the tests are stated with lists: finitely many classes
means that finitely many accepted interactions represent them all.
-/

namespace TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

namespace Interaction

/-- Isomorphism of accepted interactions. -/
instance acceptedSetoid (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) :
    Setoid {δ : Interaction ι // δ.Accepted P A c} where
  r δ δ' := Isomorphic δ.1 δ'.1
  iseqv := ⟨fun δ => Isomorphic.refl δ.1, Isomorphic.symm, Isomorphic.trans⟩

end Interaction

/-- The execution: the classes of accepted interactions up to isomorphism. -/
def Execution (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) : Type (max u) :=
  Quotient (Interaction.acceptedSetoid P A c)

namespace Execution

variable (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion)

/-- The class of an accepted interaction. -/
def mk (δ : Interaction ι) (h : δ.Accepted P A c) : Execution P A c :=
  Quotient.mk _ ⟨δ, h⟩

/-- The accepted interaction an execution fixes as the representative of a class. -/
noncomputable def out (κ : Execution P A c) : {δ : Interaction ι // δ.Accepted P A c} :=
  Classical.choose (Quotient.exists_rep κ)

theorem mk_out (κ : Execution P A c) : Quotient.mk _ (out P A c κ) = κ :=
  Classical.choose_spec (Quotient.exists_rep κ)

/-- The representative an execution fixes for a class. -/
noncomputable def rep (κ : Execution P A c) : Interaction ι :=
  (out P A c κ).1

theorem rep_accepted (κ : Execution P A c) : (rep P A c κ).Accepted P A c :=
  (out P A c κ).2

/-- An accepted interaction is isomorphic to the representative of its class. -/
theorem isomorphic_rep (δ : Interaction ι) (h : δ.Accepted P A c) :
    Interaction.Isomorphic δ (rep P A c (mk P A c δ h)) := by
  have := mk_out P A c (mk P A c δ h)
  exact Interaction.Isomorphic.symm (Quotient.exact this)

/-- The resolvent of a class: the resolvent of its representative. -/
noncomputable def resolvent [DecidableEq Symbol] (κ : Execution P A c) : Clause Symbol :=
  (rep P A c κ).resolvent P

/-- Finitely many classes: finitely many accepted interactions represent them all. -/
def FiniteClasses : Prop :=
  ∃ L : List (Interaction ι), ∀ δ : Interaction ι, δ.Accepted P A c →
    ∃ δ' ∈ L, Interaction.Isomorphic δ δ'

/-- Exactly one class. -/
def OneClass : Prop :=
  ∃ δ : Interaction ι, δ.Accepted P A c ∧
    ∀ δ' : Interaction ι, δ'.Accepted P A c → Interaction.Isomorphic δ δ'

end Execution

end TranscendentalSyntax
