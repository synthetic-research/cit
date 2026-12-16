import TranscendentalSyntax.Staging.Locations
import TranscendentalSyntax.Sources.Tests.Trefoil

/-!
# A located linear triple

The three programmes

  `Φ₁ = [−c(X), +e(X)]`, `Φ₂ = [+c(X)]` and `Φ₃ = [−e(X)]`

have a union that is located linear on every symbol (`triple`), so they meet every hypothesis of
item F30 (`Staging/Locations.lean`) with a variable:

* with the pattern `X` for both symbols (`locations`), every argument is the pattern (`arg_eq`,
  `located`);
* no symbol occurs twice with one sign, so each literal has at most one partner
  (`atMostOnePartner`);
* there are three clauses.

The variable `X` of `Φ₁` is shared by its two literals, and they face different programmes:
`−c(X)` is complementary to the literal of `Φ₂`, and `+e(X)` to that of `Φ₃`. The general
theorems give associativity on sets (`sameResolvents_bracketings`) and the trefoil property for
⊥fin on sets (`trefoil_finiteResolvents`) for this triple. The executions are not computed here,
and the counts are not compared, which needs finitely many classes for the union.

Sources. The old library's `LinearTrefoilExamples.NonVacuous`
(`Calibration/LinearTrefoilExamples.lean`), the same triple written `Φf = [−c(X), +e(X)]`,
`Φa = [+c(X)]` and `Φb = [−e(X)]`, whose union is a colour-separated linear pair there
(`NonVacuous.triple`), for item F30 of the paper's appendix on Lean declarations.
-/

namespace TranscendentalSyntax

namespace Examples

namespace LocatedLinear

open Staging

/-- The symbols of the example. -/
inductive Sym where
  | c
  | e
  deriving DecidableEq, Repr

/-- The literal `−c(X)`. -/
def minusC : Literal Sym := ⟨.neg, .c, .var 0⟩

/-- The literal `+e(X)`. -/
def plusE : Literal Sym := ⟨.pos, .e, .var 0⟩

/-- The literal `+c(X)`. -/
def plusC : Literal Sym := ⟨.pos, .c, .var 0⟩

/-- The literal `−e(X)`. -/
def minusE : Literal Sym := ⟨.neg, .e, .var 0⟩

/-- `Φ₁ = [−c(X), +e(X)]`. -/
def Φ₁ : Unit → Clause Sym := fun _ => [.literal minusC, .literal plusE]

/-- `Φ₂ = [+c(X)]`. -/
def Φ₂ : Unit → Clause Sym := fun _ => [.literal plusC]

/-- `Φ₃ = [−e(X)]`. -/
def Φ₃ : Unit → Clause Sym := fun _ => [.literal minusE]

/-- Every symbol. -/
def all : Sym → Prop := fun _ => True

/-- The locations of the example: each symbol has the pattern `X`. -/
def locations : Locations Sym where
  pattern := fun _ => .var 0
  atMostOneVariable := fun _ x hx y hy => by
    simp only [Term.vars, List.mem_singleton] at hx hy
    rw [hx, hy]

/-- Every literal of the union has the argument `X`. -/
theorem arg_eq : ∀ i (p : Nat) a, (direct Φ₁ (Sum.elim Φ₂ Φ₃) i)[p]? = some (.literal a) →
    a.arg = .var 0 := by
  rintro (⟨⟩ | ⟨⟩ | ⟨⟩) (_ | _ | p) a ha <;>
    simp [direct, Φ₁, Φ₂, Φ₃] at ha <;> rw [← ha] <;> rfl

/-- **The union is located** on every symbol: each argument is the pattern `X`. -/
theorem located : Located locations (direct Φ₁ (Sum.elim Φ₂ Φ₃)) all :=
  Located.of_rename fun i p a ha _ => ⟨id, arg_eq i p a ha⟩

/-- **Each literal of the union has at most one partner**: no symbol occurs twice with one
sign. -/
theorem atMostOnePartner : AtMostOnePartner (direct Φ₁ (Sum.elim Φ₂ Φ₃)) all := by
  refine AtMostOnePartner.of_unique ?_
  rintro (⟨⟩ | ⟨⟩ | ⟨⟩) (_ | _ | q) b (⟨⟩ | ⟨⟩ | ⟨⟩) (_ | _ | q') b' hb hb' hs hf <;>
    simp [direct, Φ₁, Φ₂, Φ₃] at hb hb' <;> subst hb <;> subst hb' <;>
    simp_all [minusC, plusE, plusC, minusE]

/-- **The union of the triple is located linear** on every symbol. -/
theorem triple : LocatedLinear locations (direct Φ₁ (Sum.elim Φ₂ Φ₃)) all :=
  ⟨located, atMostOnePartner,
    ⟨[.inl (), .inr (.inl ()), .inr (.inr ())], by rintro (⟨⟩ | ⟨⟩ | ⟨⟩) <;> simp⟩⟩

/-- **Associativity on sets holds for the triple**
(`Staging.sameResolvents_bracketings_of_locatedLinear`). -/
theorem sameResolvents_bracketings :
    Execution.SameResolvents
      (staged Φ₁ (Sum.elim Φ₂ Φ₃) (Execution.rep (Sum.elim Φ₂ Φ₃) all .maximal)) all .maximal
      (staged Φ₃ (Sum.elim Φ₁ Φ₂) (Execution.rep (Sum.elim Φ₁ Φ₂) all .maximal)) all .maximal :=
  sameResolvents_bracketings_of_locatedLinear triple

/-- **The trefoil property for ⊥fin on sets holds for the triple**
(`Orthogonal.trefoil_finiteResolvents_of_locatedLinear`). -/
theorem trefoil_finiteResolvents :
    Orthogonal.FiniteResolvents Φ₁ (Execution.resolvent (Sum.elim Φ₂ Φ₃) all .maximal) all
        .maximal ↔
      Orthogonal.FiniteResolvents (Execution.resolvent (Sum.elim Φ₁ Φ₂) all .maximal) Φ₃ all
        .maximal :=
  Orthogonal.trefoil_finiteResolvents_of_locatedLinear triple

end LocatedLinear

end Examples

end TranscendentalSyntax
