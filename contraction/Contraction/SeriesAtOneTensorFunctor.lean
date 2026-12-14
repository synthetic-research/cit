import Contraction.SeriesAtOneTensorInterchange
import Contraction.SeriesAtOneCategory
import Mathlib.CategoryTheory.Products.Basic

/-!
# Tensor bifunctor

The interchange and identity laws package the separated sum
operation into a bifunctor on the certified programme category.
No associator, unitors or coherence axioms are asserted here.
-/

namespace Contraction
namespace SeriesAtOne
namespace TensorPorts

universe v
variable {B : Type v}

open CategoryTheory

noncomputable def tensorFunctor [DecidableEq B] (T : TensorPorts B) :
    (Prog B × Prog B) ⥤ Prog B where
  obj X := T.tensorObj X.1 X.2
  map F := T.tensorArrow F.1 F.2
  map_id X := T.tensor_identity X.1 X.2
  map_comp F G := (T.tensor_compose F.1 G.1 F.2 G.2).symm

end TensorPorts
end SeriesAtOne
end Contraction
