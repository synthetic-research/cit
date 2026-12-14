import Contraction.SeriesAtOneStructuralWires
import Contraction.SeriesAtOneCategory
import Mathlib.CategoryTheory.Iso

/-!
# Structural categorical isomorphisms

A sign-preserving port bijection realizes a categorical isomorphism
by native weighted execution. The inverse is the reverse port map.
-/

namespace Contraction
namespace SeriesAtOne
namespace PortIso

universe v
variable {B : Type v} {X Y : SignedInterface B}

open CategoryTheory

noncomputable def toIso [DecidableEq B] (e : PortIso X Y) :
    CategoryTheory.Iso (C := Prog B) X Y where
  hom := e.arrow
  inv := e.symm.arrow
  hom_inv_id := e.arrow_trans_symm
  inv_hom_id := e.arrow_symm_trans

end PortIso
end SeriesAtOne
end Contraction
