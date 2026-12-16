import TranscendentalSyntax.Interactions.Solvability

/-!
# Completion

Which interactions count as complete is a predicate on interactions, separate from
the theory of interactions. An interaction is *complete* when it links every
*required* literal, and completions differ only in which literals they require:

* `all` requires none: every solvable admissible interaction is kept, as in
  resolution;
* `closed` requires every literal whose symbol is in `A`: Maestracci's saturation
  (thesis, Definition 431), and Girard's normal forms;
* `maximal` requires every literal whose symbol is in `A` and that is complementary
  to a literal of the programme. These are the *structurally maximal*
  interactions, ES2022's saturated diagrams (Definition 2.19; the paper's
  Fact 2.10): the maximal elements of the order in which one admissible
  interaction extends another, an order that ignores solvability.

Closure's requirement depends only on symbols; structural maximality's depends on
the whole programme.
-/

namespace TranscendentalSyntax

universe u v

/-- Which literals a completion requires an interaction to link. -/
inductive Completion where
  /-- No requirement. -/
  | all
  /-- Every literal whose symbol is selected. -/
  | closed
  /-- Every literal whose symbol is selected and that is complementary to a literal
  of the programme: structural maximality. -/
  | maximal
  deriving DecidableEq, Repr

variable {ι : Type u} {Symbol : Type v}

/-- The literal `a` is complementary to some literal of the programme `P`. -/
def HasPartner (P : ι → Clause Symbol) (a : Literal Symbol) : Prop :=
  ∃ (i : ι) (k : Nat) (b : Literal Symbol),
    (P i)[k]? = some (Item.literal b) ∧ a.Complementary b

/-- The literals a completion requires, given the programme and the selected symbols. -/
def Completion.Requires (P : ι → Clause Symbol) (A : Symbol → Prop) :
    Completion → Literal Symbol → Prop
  | .all, _ => False
  | .closed, a => A a.symbol
  | .maximal, a => A a.symbol ∧ HasPartner P a

namespace Interaction

/-- An interaction is complete when every required literal at one of its occurrences
is linked. -/
def Complete (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion)
    (δ : Interaction ι) : Prop :=
  ∀ o a, δ.literal P o = some a → c.Requires P A a → o ∈ δ.endpoints

/-- The interactions an execution keeps: admissible on `A`, solvable and complete. -/
structure Accepted (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion)
    (δ : Interaction ι) : Prop where
  admissible : δ.Admissible P A
  solvable : δ.Solvable P
  complete : δ.Complete P A c

end Interaction

end TranscendentalSyntax
