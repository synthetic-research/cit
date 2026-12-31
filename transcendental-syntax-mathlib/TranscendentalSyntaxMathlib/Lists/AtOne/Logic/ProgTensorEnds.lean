import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ProgSlackTensor
import TranscendentalSyntaxMathlib.Types.TensorEnds

/-!
# The ends of a tensor in the paper's own `Prog`

Paper III (Logic) at main 2edd31c7, Proposition 4.13 (LOG-040), for the paper's own `Prog`
(`InterfaceProg Sym`, the interfaces in an infinite set `Sym` of symbols), at every focus on its
scalars, with its par and its units. `Types/` proves the proposition over a monoidal category
with a focus, with the par defined without duals; that par and its unit are the paper's,
`A ⅋ B = (A* ⊗ B*)*` and `⊥ = 1*`, by equalities of slack types
(`InterfaceProg.intervalPar_eq_dualType_intervalTensor`,
`InterfaceProg.parUnit_eq_dualType_intervalUnit`, from `Lists/AtOne/Logic/ProgSlackTensor.lean`).
So, for interval types `A` and `B`:

* (1) without the par half of its last sentence: `low(A ⊗ B) = low A ⊗ low B` and
  `up(A ⅋ B) = up A ⅋ up B`, the identity a map `up(A ⊗ B) ⟶ up A ⊗ up B` and a map
  `low A ⅋ low B ⟶ low(A ⅋ B)`, and `low` and `up` fixing the units `1` and `⊥`
  (`Types/Tensor.lean`, `Types/Par.lean`); and the tensor half of the last sentence, `low`
  strict and `up` oplax monoidal for the tensor, with identities as comparison maps
  (`Types/TensorEnds.lean`);
* (2) the ends of every bracketed tensor, the empty one included (`Types/TensorEnds.lean`);

all in one statement, `InterfaceProg.endsTensor`. The par half of the last sentence of (1),
`low` lax and `up` strict monoidal for the par, needs a monoidal structure for the par on
interval and tight types, which Lean does not define.

Package declarations used: `InterfaceProg.dualType` (from `Lists/AtOne/Logic/ProgDuals.lean`);
`InterfaceProg.intervalPar_eq_dualType_intervalTensor`,
`InterfaceProg.parUnit_eq_dualType_intervalUnit` (from `Lists/AtOne/Logic/ProgSlackTensor.lean`);
`InterfaceProg` (from `Lists/AtOne/Prog/Interfaces.lean`); `Logic.IntervalType.low`,
`Logic.IntervalType.up`, `Logic.SlackType.ival` (from `Types/Intervals.lean`);
`Logic.SlackType.intervalPar`, `Logic.SlackType.isMap_low_intervalPar`,
`Logic.SlackType.low_intervalUnit`, `Logic.SlackType.low_parUnit`, `Logic.SlackType.up_intervalPar`,
`Logic.SlackType.up_intervalUnit`, `Logic.SlackType.up_parUnit` (from `Types/Par.lean`);
`Logic.Focus`, `Logic.Focus.closure`, `Logic.Focus.testPolar` (from `Types/Polars.lean`);
`Logic.Focus.accepted` (from `Types/Scalars.lean`); `Logic.SlackType.intervalTensor`,
`Logic.SlackType.intervalUnit`, `Logic.SlackType.isMap_up_intervalTensor`,
`Logic.SlackType.low_intervalTensor`, `Logic.SlackType.parUnit` (from `Types/Tensor.lean`);
`Logic.IntervalType.Bracketing`, `Logic.IntervalType.Bracketing.Leaf`,
`Logic.IntervalType.Bracketing.ends`, `Logic.IntervalType.Bracketing.tensor`,
`Logic.IntervalType.Bracketing.term`, `Logic.IntervalType.Bracketing.testPolar_unit_tests`,
`Logic.IntervalType.Bracketing.unit`, `Logic.IntervalType.Bracketing.upCount`,
`Logic.IntervalType.low_ε_hom_hom`, `Logic.IntervalType.low_μ_hom_hom`,
`Logic.IntervalType.up_δ_hom_hom`, `Logic.IntervalType.up_η_hom_hom` (from `Types/TensorEnds.lean`);
`Logic.IntervalType`, `Logic.SlackType`, `Logic.SlackType.Hom.hom`, `Logic.SlackType.IsInterval`,
`Logic.SlackType.IsMap`, `Logic.SlackType.points`, `Logic.SlackType.tests` (from
`Types/Types.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

universe u

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory Set Contraction.Logic Contraction.Logic.SlackType

namespace InterfaceProg

variable {Sym : Type u} [Infinite Sym]
variable (q : Focus (𝟙_ (InterfaceProg Sym)) (𝟙_ (InterfaceProg Sym)))

/-- **Proposition 4.13** (Paper III at main 2edd31c7, LOG-040) for the paper's own `Prog`, with
its par and its units: `A ⅋ B = (A* ⊗ B*)*` and `⊥ = 1*` as equalities, by which
`Contraction.Logic.SlackType.intervalPar` and `Contraction.Logic.SlackType.parUnit` are the
paper's par and its unit; (1) `low(A ⊗ B) = low A ⊗ low B` and `up(A ⅋ B) = up A ⅋ up B`, the
identity a map `up(A ⊗ B) ⟶ up A ⊗ up B` and a map `low A ⅋ low B ⟶ low(A ⅋ B)`, and `low` and
`up` fixing the units `1` and `⊥`; the tensor half of the last sentence of (1), `low` strict
monoidal and `up` oplax monoidal for the tensor, with identities as comparison maps
(`Contraction.Logic.IntervalType.lowMonoidal`, `Contraction.Logic.IntervalType.upOplaxMonoidal`);
and (2), the ends of every bracketed tensor, the empty one included. -/
theorem endsTensor :
    (∀ A B : SlackType q,
      intervalPar A B = dualType q (intervalTensor (dualType q A) (dualType q B))) ∧
    parUnit q = dualType q (intervalUnit q) ∧
    (∀ {A B : SlackType q}, IsInterval q A → IsInterval q B →
      ival q (intervalTensor A B).points (intervalTensor A B).points subset_rfl =
          intervalTensor (ival q A.points A.points subset_rfl)
            (ival q B.points B.points subset_rfl) ∧
        ival q (q.testPolar (intervalPar A B).tests) (q.testPolar (intervalPar A B).tests)
            subset_rfl =
          intervalPar (ival q (q.testPolar A.tests) (q.testPolar A.tests) subset_rfl)
            (ival q (q.testPolar B.tests) (q.testPolar B.tests) subset_rfl) ∧
        IsMap (ival q (q.testPolar (intervalTensor A B).tests)
            (q.testPolar (intervalTensor A B).tests) subset_rfl)
          (intervalTensor (ival q (q.testPolar A.tests) (q.testPolar A.tests) subset_rfl)
            (ival q (q.testPolar B.tests) (q.testPolar B.tests) subset_rfl)) (𝟙 _) ∧
        IsMap (intervalPar (ival q A.points A.points subset_rfl)
            (ival q B.points B.points subset_rfl))
          (ival q (intervalPar A B).points (intervalPar A B).points subset_rfl) (𝟙 _)) ∧
    ival q (intervalUnit q).points (intervalUnit q).points subset_rfl = intervalUnit q ∧
    ival q (q.testPolar (intervalUnit q).tests) (q.testPolar (intervalUnit q).tests) subset_rfl =
      intervalUnit q ∧
    ival q (parUnit q).points (parUnit q).points subset_rfl = parUnit q ∧
    ival q (q.testPolar (parUnit q).tests) (q.testPolar (parUnit q).tests) subset_rfl =
      parUnit q ∧
    (∀ A B : IntervalType q, (Functor.LaxMonoidal.μ (IntervalType.low q) A B).hom.hom = 𝟙 _) ∧
    (Functor.LaxMonoidal.ε (IntervalType.low q)).hom.hom = 𝟙 _ ∧
    (∀ A B : IntervalType q, (Functor.OplaxMonoidal.δ (IntervalType.up q) A B).hom.hom = 𝟙 _) ∧
    (Functor.OplaxMonoidal.η (IntervalType.up q)).hom.hom = 𝟙 _ ∧
    (∀ b : IntervalType.Bracketing q,
      b.tensor.obj.points = b.term 0 ∧
        q.testPolar b.tensor.obj.tests = q.closure (⋃ (i) (_ : b.upCount i ≤ 1), b.term i) ∧
        (∀ i, b.term 0 ⊆ b.term i) ∧
        (Nonempty b.Leaf →
          q.testPolar b.tensor.obj.tests = q.closure (⋃ (i) (_ : b.upCount i = 1), b.term i))) ∧
    q.testPolar (IntervalType.Bracketing.unit : IntervalType.Bracketing q).tensor.obj.tests =
      q.testPolar q.accepted :=
  ⟨intervalPar_eq_dualType_intervalTensor q, parUnit_eq_dualType_intervalUnit q,
    fun hA hB => ⟨low_intervalTensor hA hB, up_intervalPar hA hB, isMap_up_intervalTensor hA hB,
      isMap_low_intervalPar hA hB⟩,
    low_intervalUnit q, up_intervalUnit q, low_parUnit q, up_parUnit q,
    IntervalType.low_μ_hom_hom, IntervalType.low_ε_hom_hom, IntervalType.up_δ_hom_hom,
    IntervalType.up_η_hom_hom, IntervalType.Bracketing.ends,
    IntervalType.Bracketing.testPolar_unit_tests⟩

end InterfaceProg

end Contraction.AtOne
