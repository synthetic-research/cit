import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import TranscendentalSyntaxMathlib.Algebra.CofreeComonoids

/-!
# Lafont categories

Paper III (Logic) at main 3bba7dd3, Section 7.5, after Melliès (2009, §7.2): a symmetric monoidal
closed category is a **Lafont category** when every object has a cofree commutative comonoid
(`Contraction.IsLafont`), with the cofree commutative comonoids of
`Algebra/CofreeComonoids.lean` (`CofreeCommComon`). This module has no model;
`Lists/AtOne/Cfg/CodeRetracts.lean` shows that Kar(Cfg) is a Lafont category.

Not here: the paper's reading of the definition, that the forgetful functor from the commutative
comonoids has a right adjoint.

Package declarations used: `CofreeCommComon` (from `Algebra/CofreeComonoids.lean`).

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open CategoryTheory MonoidalCategory

universe v u

/-- **A Lafont category** (Paper III at main 3bba7dd3, Section 7.5, after Melliès 2009, §7.2): a
symmetric monoidal closed category in which every object has a cofree commutative comonoid. -/
class IsLafont (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalClosed C] : Prop where
  /-- Every object has a cofree commutative comonoid. -/
  nonempty_cofreeCommComon (Y : C) : Nonempty (CofreeCommComon Y)

end Contraction
