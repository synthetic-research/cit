import TranscendentalSyntax.Width.BinaryClauses.Size
import TranscendentalSyntaxMathlib.Width.BalancedProducts

/-!
# The residuals of paths of balanced flows

Proposition 2.8 (RES-009), "Paths and cycles", of Paper IV (Resources) at main 34894def, its
last sentence, at every rank: if the flows of the instances of a path are balanced
(Definition 2.3, RES-004), its residual is a balanced flow, whose height is at most the largest
height of these flows (`path_balanced`). Hence the residual of an accepted interaction of
balanced flows is `[ ]` or a balanced flow (`accepted_balanced`), and so is the residual of every
class of an execution of balanced flows (`execution_balanced`). The three theorems hold under
every completion `c`, since their proofs use only that the interaction is admissible and
solvable; the paper's statement, under completeness, is the instance `c = .closed`.

The core proves the rest of the proposition, for the programmes of flows `programme F`. An
admissible interaction has an order of its instances (`order_exists`); it is a cycle when the
last instance of the order is linked to the first (`Edge`), and a path otherwise. A cycle leaves
no occurrence unlinked (`cycle_unlinked`), so its literals are on `A`, the paper's `R`
(`Admissible.complementary`), and its residual is `[ ]` (`cycle_resolventWith`). A path leaves
unlinked exactly the negative literal of its first instance and the positive literal of its last
(`path_unlinked`), whose symbols are not in `A` under completeness (`unlinked_unselected`), and
its residual is the flow of their arguments under the unifier (`open_resolventWith_perm`). So
the two cases exclude each other. The core proves the balance for flows of at most two variables
(`accepted_capped`). The proof here is the core's, without that cap: the path is read as the
path of the terms of its flows, renamed apart (`readPath`), and Lemma 2.7 (RES-008) at every
rank (`balanced_products`) gives the balance and the height of its principal product. Renaming
the variables of a flow by `slot n`, as an interaction renames its instance `n`, keeps the
balance (`balanced_rename`), and every renaming keeps the heights (`flowHeight_rename`).

The height is bounded by every bound `H` on the heights of the flows of the instances, and the
largest of these heights is the least such `H`.

Uses, from the core: `Term` with `subst` and `Term.rename`; `Sign.neg`, `Sign.pos`; `Literal`
with `arg`, `sign`; `Item.literal`; `Clause`; `ResourceInteraction.Flow` with `left`, `right`;
`programme`, `Edge`, `Order`, `order_exists`, `leftArg`, `rightArg`, `leftArg_eq`, `rightArg_eq`,
`readPath`, `read_first`, `read_last`, `read_allRules`, `read_interaction_fresh`,
`read_principal`, `open_resolventWith_perm`, `cycle_resolventWith`, `capped_rename`,
`ResourceInteraction.height_rename`; `slot`; `Interaction` with `instances`, `Accepted` (with
`Accepted.admissible`, `Accepted.solvable`), `Admissible`, `equations`, `resolvent`,
`solvable_iff_unifier`, `unifier_principal`; `Completion`; `Execution` with `resolvent`,
`rep_accepted`; `ResourcePath.Path.allRules`; `ResourceClosure.cappedRule_iff`,
`distinctVars`; `FiniteUnification.Principal`. From this package: `Width/BalancedProducts.lean`
(`Balanced`, `balanced_of_cappedRule`, `balanced_products`) and `Width/GradedFlows.lean`
(`flowHeight`, `maxHeight`, `maxHeight_le_of_allRules`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure ResourceInteraction FiniteUnification

universe u v
variable {Symbol : Type u} {ι : Type v}
variable {F : ι → ResourceInteraction.Flow Symbol} {δ : TranscendentalSyntax.Interaction ι}
  {A : Symbol → Prop} {c : Completion}

/-- Renaming the variables of a balanced flow by `slot n`, as an interaction renames the flow of
its instance `n`, keeps it balanced. -/
theorem balanced_rename (n : Nat) {a b : Term Symbol} (h : Balanced a b) :
    Balanced (a.rename (slot n)) (b.rename (slot n)) :=
  balanced_of_cappedRule
    (capped_rename (k := distinctVars a b) (cappedRule_iff.mpr ⟨h, Nat.le_refl _⟩))

/-- Renaming the variables of a flow keeps its height. -/
theorem flowHeight_rename (f : Nat → Nat) (a b : Term Symbol) :
    flowHeight (a.rename f) (b.rename f) = flowHeight a b := by
  simp only [flowHeight, ResourceInteraction.height_rename]

/-- The flows read along an order of an interaction are balanced when the flows of its
instances are. -/
theorem read_balanced {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (hF : ∀ i ∈ δ.instances, Balanced (F i).left (F i).right) :
    (readPath (leftArg F δ) (rightArg F δ) x 0 d).allRules Balanced := by
  apply read_allRules
  intro j _ hj
  have hj' := h.1.1 j (by omega)
  rw [leftArg_eq (List.getElem?_eq_getElem hj'), rightArg_eq (List.getElem?_eq_getElem hj')]
  exact balanced_rename (x j) (hF _ (List.getElem_mem hj'))

/-- The flows read along an order of an interaction have heights at most `H` when the flows of
its instances do. -/
theorem read_maxHeight {d : Nat} {x : Nat → Nat} (h : Order δ d x) {H : Nat}
    (hH : ∀ i ∈ δ.instances, flowHeight (F i).left (F i).right ≤ H) :
    maxHeight (readPath (leftArg F δ) (rightArg F δ) x 0 d) ≤ H := by
  apply maxHeight_le_of_allRules
  apply read_allRules
  intro j _ hj
  have hj' := h.1.1 j (by omega)
  show flowHeight (leftArg F δ (x j)) (rightArg F δ (x j)) ≤ H
  rw [leftArg_eq (List.getElem?_eq_getElem hj'), rightArg_eq (List.getElem?_eq_getElem hj'),
    flowHeight_rename]
  exact hH _ (List.getElem_mem hj')

/-- Along an order of an admissible interaction that is a path, the flow of the first negative
and the last positive argument under a principal unifier is balanced, of height at most `H`,
when the flows of the instances are balanced, of heights at most `H`. -/
theorem ordered_principal_balanced {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : ¬ Edge δ (x d) (x 0))
    (hF : ∀ i ∈ δ.instances, Balanced (F i).left (F i).right) {H : Nat}
    (hH : ∀ i ∈ δ.instances, flowHeight (F i).left (F i).right ≤ H)
    {μ : Nat → Term Symbol} (hm : Principal (δ.equations (programme F)) μ) :
    Balanced ((leftArg F δ (x 0)).subst μ) ((rightArg F δ (x d)).subst μ) ∧
      flowHeight ((leftArg F δ (x 0)).subst μ) ((rightArg F δ (x d)).subst μ) ≤ H := by
  have he := balanced_products (readPath (leftArg F δ) (rightArg F δ) x 0 d)
    (read_interaction_fresh h) (read_balanced h hF) (read_principal h ha hc hm)
  simp only [read_first, read_last, Nat.zero_add] at he
  exact ⟨he.1, Nat.le_trans he.2 (read_maxHeight h hH)⟩

/-- **Proposition 2.8 (RES-009), its last sentence, at every rank.** If an interaction of a
programme of flows, accepted on `A` under a completion `c`, is a path, and the flows of its
instances are balanced, of heights at most `H`, then its residual is a balanced flow, of height
at most `H`. The paper's statement, under completeness, is the instance `c = .closed`. -/
theorem path_balanced [DecidableEq Symbol] {d : Nat} {x : Nat → Nat}
    (h : δ.Accepted (programme F) A c) (ho : Order δ d x) (hc : ¬ Edge δ (x d) (x 0))
    (hF : ∀ i ∈ δ.instances, Balanced (F i).left (F i).right) {H : Nat}
    (hH : ∀ i ∈ δ.instances, flowHeight (F i).left (F i).right ≤ H) :
    ∃ a b : Literal Symbol, a.sign = .neg ∧ b.sign = .pos ∧
      Balanced a.arg b.arg ∧ flowHeight a.arg b.arg ≤ H ∧
        (δ.resolvent (programme F)).Perm [.literal a, .literal b] := by
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.mp h.solvable
  rw [Interaction.resolvent, hμ, Option.getD_some]
  obtain ⟨a, b, ha, hb, harg, hbr, hp⟩ := open_resolventWith_perm ho h.admissible hc μ
  obtain ⟨hbal, hhgt⟩ :=
    ordered_principal_balanced ho h.admissible hc hF hH (Interaction.unifier_principal hμ)
  refine ⟨a, b, ha, hb, ?_, ?_, hp⟩
  · rw [harg, hbr]
    exact hbal
  · rw [harg, hbr]
    exact hhgt

/-- A clause that is empty, or the two literals of a balanced flow of height at most `H`, its
negative literal first or second. -/
def BalancedClause (H : Nat) (C : Clause Symbol) : Prop :=
  C = [] ∨ ∃ a b : Literal Symbol, a.sign = .neg ∧ b.sign = .pos ∧
    Balanced a.arg b.arg ∧ flowHeight a.arg b.arg ≤ H ∧ C.Perm [.literal a, .literal b]

/-- **Paths and cycles of balanced flows** (Proposition 2.8, RES-009). The residual of an
interaction of a programme of flows, accepted on `A` under a completion `c`, whose instances
have balanced flows of heights at most `H`, is `[ ]`, for a cycle, or a balanced flow of height
at most `H`, for a path. The paper's statement, under completeness, is the instance
`c = .closed`. -/
theorem accepted_balanced [DecidableEq Symbol]
    (hF : ∀ i ∈ δ.instances, Balanced (F i).left (F i).right) {H : Nat}
    (hH : ∀ i ∈ δ.instances, flowHeight (F i).left (F i).right ≤ H)
    (h : δ.Accepted (programme F) A c) :
    BalancedClause H (δ.resolvent (programme F)) := by
  obtain ⟨d, x, ho⟩ := order_exists h.admissible
  by_cases hc : Edge δ (x d) (x 0)
  · obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.mp h.solvable
    rw [Interaction.resolvent, hμ, Option.getD_some]
    exact Or.inl (cycle_resolventWith ho h.admissible hc μ)
  · exact Or.inr (path_balanced h ho hc hF hH)

/-- The residual of every class of the execution, under a completion `c`, of a programme of
balanced flows of heights at most `H` is `[ ]` or a balanced flow of height at most `H`; under
completeness, `c = .closed`. -/
theorem execution_balanced [DecidableEq Symbol]
    (hF : ∀ i, Balanced (F i).left (F i).right) {H : Nat}
    (hH : ∀ i, flowHeight (F i).left (F i).right ≤ H)
    (κ : Execution (programme F) A c) :
    BalancedClause H (Execution.resolvent (programme F) A c κ) :=
  accepted_balanced (fun i _ => hF i) (fun i _ => hH i)
    (Execution.rep_accepted (programme F) A c κ)

end GradedFlows
end Contraction
