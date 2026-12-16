import TranscendentalSyntax.Terms.Unification.Obstructions

/-!
# Study 21 — Total certified unification result type

The direct recursive solver constructs one of these two proof-bearing
outcomes without a fuel-exhaustion case.
-/

namespace TranscendentalSyntax
namespace TotalUnification

universe u
variable {Symbol : Type u}

open FiniteUnification

inductive Result (eqs : List (Equation Symbol)) where
  | solved (μ : Nat → Term Symbol) (certificate : Derivation eqs μ)
  | impossible (refutation : UnificationObstructions.Unsatisfiable eqs)

end TotalUnification
end TranscendentalSyntax
