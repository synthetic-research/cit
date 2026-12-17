import Mathlib.RingTheory.Derivation.Basic
import TranscendentalSyntaxMathlib.ContractionSystems.ContractionOrderTwo

/-!
# The fusion bracket as a derivation

Paper II (Algebra) at main 1bc4e5e9, Proposition 3.7(2) (ALG-019), *Contraction is of order two*,
in the terms of Mathlib's `Derivation`: the fusion bracket of Definition 3.5 (ALG-017) is a
derivation in each argument.

* `OrderAtMostTwo.fusionDerivation` and `OrderAtMostTwo.fusionDerivationLeft`: for a linear
  operator `T` of order at most two on a commutative `k`-algebra `A`, the maps `{x, ·}` and
  `{·, x}` are `k`-linear derivations of `A`, and they agree (`fusionDerivationLeft_eq`), the
  bracket being symmetric.
* `orderAtMostTwo_iff_exists_derivation`: `T` is of order at most two exactly when each `{x, ·}` is
  a derivation of `A`.
* `LinearContractionSystem.fusionDerivation`: under (C2) and (C3), on the configuration algebra
  `Λ(𝕂)` (the paragraph after Lemma 3.2, ALG-014) of a linear contraction system (Definition 3.1,
  ALG-013), the bracket `{x, ·}_B` of the contraction operator `D_B` (Definition 3.3, ALG-015) is
  a derivation of `Λ(𝕂)`.

The package declarations used are `fusionBracket`, `fusionBracket_comm`, `fusionBracket_add_left`,
`fusionBracket_add_right`, `fusionBracket_smul_left`, `fusionBracket_smul_right`,
`OrderAtMostTwo`, `OrderAtMostTwo.map_one` and `OrderAtMostTwo.fusionBracket_mul_left`
(`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`); and `ClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`), `classContraction` and
`orderAtMostTwo_classContraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`). No core declaration
is used.
-/

namespace Contraction

section Operators

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] {T : Module.End k A}

/-- The fusion bracket `{x, ·}` of an operator of order at most two, a derivation of `A`
(Proposition 3.7(2), Paper II (Algebra) at main 1bc4e5e9, ALG-019). -/
def OrderAtMostTwo.fusionDerivation (h : OrderAtMostTwo T) (x : A) : Derivation k A A where
  toFun y := fusionBracket T x y
  map_add' y y' := fusionBracket_add_right T x y y'
  map_smul' c y := fusionBracket_smul_right T c x y
  map_one_eq_zero' := by
    change fusionBracket T x 1 = 0
    rw [fusionBracket, mul_one, mul_one, h.map_one, mul_zero, sub_self, sub_zero]
  leibniz' y z := by
    change fusionBracket T x (y * z) = y • fusionBracket T x z + z • fusionBracket T x y
    rw [h, smul_eq_mul, smul_eq_mul]
    ring

@[simp] theorem OrderAtMostTwo.fusionDerivation_apply (h : OrderAtMostTwo T) (x y : A) :
    h.fusionDerivation x y = fusionBracket T x y :=
  rfl

/-- The fusion bracket `{·, x}` of an operator of order at most two, a derivation of `A`
(Proposition 3.7(2), Paper II (Algebra) at main 1bc4e5e9, ALG-019). -/
def OrderAtMostTwo.fusionDerivationLeft (h : OrderAtMostTwo T) (x : A) : Derivation k A A where
  toFun y := fusionBracket T y x
  map_add' y y' := fusionBracket_add_left T y y' x
  map_smul' c y := fusionBracket_smul_left T c y x
  map_one_eq_zero' := by
    change fusionBracket T 1 x = 0
    rw [fusionBracket, one_mul, one_mul, h.map_one, zero_mul, sub_zero, sub_self]
  leibniz' y z := by
    change fusionBracket T (y * z) x = y • fusionBracket T z x + z • fusionBracket T y x
    rw [h.fusionBracket_mul_left, smul_eq_mul, smul_eq_mul]
    ring

@[simp] theorem OrderAtMostTwo.fusionDerivationLeft_apply (h : OrderAtMostTwo T) (x y : A) :
    h.fusionDerivationLeft x y = fusionBracket T y x :=
  rfl

/-- The two derivations agree, the bracket being symmetric. -/
theorem OrderAtMostTwo.fusionDerivationLeft_eq (h : OrderAtMostTwo T) (x : A) :
    h.fusionDerivationLeft x = h.fusionDerivation x :=
  Derivation.ext fun y => fusionBracket_comm T y x

/-- An operator is of order at most two exactly when its bracket with each element is a
derivation. -/
theorem orderAtMostTwo_iff_exists_derivation :
    OrderAtMostTwo T ↔ ∃ δ : A → Derivation k A A, ∀ x y, δ x y = fusionBracket T x y := by
  refine ⟨fun h => ⟨h.fusionDerivation, h.fusionDerivation_apply⟩, ?_⟩
  rintro ⟨δ, hδ⟩ x y z
  rw [← hδ, ← hδ, ← hδ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

end Operators

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf) [Infinite Pos]

/-- **Proposition 3.7(2)** (Paper II (Algebra) at main 1bc4e5e9, ALG-019) as a Mathlib derivation:
under (C2) and (C3), the fusion bracket `{x, ·}_B` of `D_B` is a derivation of `Λ(𝕂)`. -/
noncomputable def fusionDerivation (h2 : K.Natural) (h3 : K.Local) (B : Set Sym)
    (x : K.ClassAlgebra) : Derivation k K.ClassAlgebra K.ClassAlgebra :=
  (K.orderAtMostTwo_classContraction h2 h3 B).fusionDerivation x

theorem fusionDerivation_apply (h2 : K.Natural) (h3 : K.Local) (B : Set Sym)
    (x y : K.ClassAlgebra) :
    K.fusionDerivation h2 h3 B x y = fusionBracket (K.classContraction B) x y :=
  rfl

end LinearContractionSystem

end Contraction
