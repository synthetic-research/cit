import Contraction.SeriesAtOneWireClass
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of programmes at one

Objects are finite signed interfaces over Base; arrows are the
exact configuration series in the fixed ambient alphabet Nat × Base
with source and target tags 0 and 1. The category laws are the
weighted wire unit theorems and global staging associativity.

This is the tagged-alphabet realization of Prog. It makes no claim
that arbitrary untagged alphabets are equivalent to this realization,
and does not yet supply a tensor or compact structure.
-/

namespace Contraction
namespace SeriesAtOne

universe v

/-- Objects of the fixed-copy programme category. -/
def Prog (Base : Type v) := SignedInterface Base

namespace Prog

variable {Base : Type v}

noncomputable instance [DecidableEq Base] : CategoryTheory.Category (Prog Base) where
  Hom X Y := Tagged.Arrow X Y
  id X := Tagged.identity X
  comp F G := Tagged.compose F G
  id_comp F := Tagged.identity_compose F
  comp_id F := Tagged.compose_identity F
  assoc F G H := Tagged.compose_assoc F G H

end Prog
end SeriesAtOne
end Contraction
