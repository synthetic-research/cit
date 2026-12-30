import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceEvaluations
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceScalars
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ProgDuals
import TranscendentalSyntaxMathlib.Types.Par

/-!
# The par of the paper's own `Prog`

Paper III (Logic) at main 34894def, Definition 4.9 (LOG-036), Proposition 4.10 (LOG-037) and
Theorem 4.11 (LOG-038), for the paper's own `Prog` (`InterfaceProg Sym`, the interfaces in an
infinite set `Sym` of symbols) at every focus `q` on its scalars. Lean defines the slack par and
the interval par without duals, on `R ⊗ S` (`Logic.SlackType.par`, `Logic.SlackType.intervalPar`,
with the units `Logic.SlackType.slackParUnit` and `Logic.SlackType.parUnit`), and reads the par of
`A*` and `B` as the internal hom (`Logic.SlackType.linearHom`, `Logic.SlackType.intervalHom`). For
the paper's own `Prog`, with the dual `A* = (R*, X, U)` of `InterfaceProg.dualType`, these are the
paper's definitions:

* `(R* ⊗ S*)* = R ⊗ S` for all interfaces, with or without common symbols, and `I* = I`
  (`Interface.dual_tensor_dual`, `Interface.dual_empty`, `InterfaceProg.dual_tensor_dual`,
  `InterfaceProg.dual_tensorUnit`): the tensor of the duals has the symbols of `R ⊗ S`, as the
  copies of Definition 2.7 read only the symbols, and its dual has the signs of `R ⊗ S`.
* `A ⅋s B = (A* ⊗s B*)*` and `⊥s = 1s*`, as isomorphisms of slack types along these equalities,
  the identity on series (`InterfaceProg.parDualIso`, `InterfaceProg.slackParUnitDualIso`); for
  interval types, likewise as isomorphisms along these equalities, `A ⅋ B = (A* ⊗ B*)*` and
  `⊥ = 1*` (`InterfaceProg.intervalParDualIso`, `InterfaceProg.parUnitDualIso`), as the dual of
  `clp(A)` is `clt(A*)` (`InterfaceProg.dualType_closePointsObj`) and `pol(q) = Stab(q)` on the
  tests of `I`, the scalars commuting.
* The par of `A*` and `B` is the internal hom `A ⊸ B`, an equality of slack types on `R* ⊗ S`
  (`InterfaceProg.par_dualType_eq_linearHom`), and the interval par of `A*` and `B` is
  `clt(A ⊸ B)` (`InterfaceProg.intervalPar_dualType_eq_intervalHom`).

The proofs read the points and tests of the duals with their series, by the theorems of
`Lists/AtOne/Prog/InterfaceEvaluations.lean`: a partial evaluation on the duals is the partial
evaluation on `R ⊗ S` (`InterfaceProg.pointTest_coevalLeft`, `InterfaceProg.pointTest_coevalRight`,
`InterfaceProg.evalLeft_pointDualTest`, `InterfaceProg.evalRight_pointDualTest`), the sums of
tests are the duals of the sums of points (`InterfaceProg.eqToHom_comp_pointTest_sumOfPoints`,
`InterfaceProg.pointTest_sumOfPoints`), a scalar is the same series on `I` and on `I*`
(`InterfaceProg.testPoint_tensorUnit`, `InterfaceProg.pointTest_tensorUnit`), and on `R* ⊗ S` the
partial evaluations of a point of the internal hom are those of the morphism that it names
(`InterfaceProg.coevalLeft_pointTest`, `InterfaceProg.coevalRight_eq_testPoint`,
`InterfaceProg.sumOfTests_pointTest`).

Package declarations used: `Logic.Prog.Hom.series`, `Logic.Prog.hom_ext` (from
`ExecutionRules/Category.lean`); `Logic.ExecutionRules`, `Logic.ExecutionRules.execute`,
`Logic.ExecutionRules.relabel`, `Logic.ExecutionRules.relabel_congr`,
`Logic.ExecutionRules.relabel_injective`, `Logic.ExecutionRules.relabel_refl` (from
`ExecutionRules/Rules.lean`); `InterfaceProg.comp_ihomUnitIso_hom`, `InterfaceProg.dualType`,
`InterfaceProg.ihomUnitIso`, `InterfaceProg.polar_image_testPoint`,
`InterfaceProg.testPolar_image_pointTest` (from `Lists/AtOne/Logic/ProgDuals.lean`);
`InterfaceProg.cap_point`, `InterfaceProg.comp_eqToHom_hom_series`,
`InterfaceProg.eqToHom_comp_hom_series`, `InterfaceProg.pointTest`, `InterfaceProg.testPoint` (from
`Lists/AtOne/Prog/InterfaceDuals.lean`); `InterfaceProg.elim_empty`, `InterfaceProg.pointAt`,
`InterfaceProg.pointTest_hom_series`, `InterfaceProg.relabel_coevalLeft`,
`InterfaceProg.relabel_coevalRight`, `InterfaceProg.relabel_evalLeft`,
`InterfaceProg.relabel_evalRight`, `InterfaceProg.relabel_pointAt_testPoint`,
`InterfaceProg.relabel_sumOfPoints`, `InterfaceProg.relabel_sumOfTests`,
`InterfaceProg.relabel_testAt_pointTest`, `InterfaceProg.tensorAt`, `InterfaceProg.testAt`,
`InterfaceProg.testPoint_hom_series` (from `Lists/AtOne/Prog/InterfaceEvaluations.lean`);
`InterfaceProg.comp_comm` (from `Lists/AtOne/Prog/InterfaceScalars.lean`); `Interface`,
`Interface.dual`, `Interface.empty`, `Interface.ofEmbeddingEquiv`, `Interface.sign`,
`Interface.symbols`, `Interface.tensor`, `Interface.tensorPlace`, `InterfaceProg`,
`InterfaceProg.dual`, `InterfaceProg.empty` (from `Lists/AtOne/Prog/Interfaces.lean`);
`SortedSeries` (from `Lists/AtOne/Prog/Rules.lean`); `Logic.SlackType.HasClosedTests`,
`Logic.SlackType.closePointsObj`, `Logic.SlackType.closeTests`, `Logic.SlackType.closeTestsObj`
(from `Types/Closing.lean`); `Logic.SlackType.intervalHom`, `Logic.SlackType.linearHom`,
`Logic.evalTest`, `Logic.pointHom` (from `Types/Currying.lean`); `Logic.SlackType.slackParUnit`
(from `Types/Monoidal.lean`); `Logic.SlackType.intervalPar`, `Logic.SlackType.par`,
`Logic.coevalLeft`, `Logic.coevalRight` (from `Types/Par.lean`); `Logic.Focus`,
`Logic.Focus.closure`, `Logic.Focus.closure_eq_testPolar`, `Logic.Focus.testClosure`,
`Logic.Focus.testClosure_eq_polar` (from `Types/Polars.lean`); `Logic.Focus.absorbed`,
`Logic.Focus.accepted`, `Logic.Focus.testPolar_accepted_of_comm` (from `Types/Scalars.lean`);
`Logic.SlackType.intervalTensor`, `Logic.SlackType.intervalUnit`, `Logic.SlackType.parUnit`,
`Logic.SlackType.tensor`, `Logic.SlackType.tensorUnit`, `Logic.evalLeft`, `Logic.evalRight`,
`Logic.sumOfPoints`, `Logic.sumOfTests`, `Logic.testSums` (from `Types/Tensor.lean`);
`Logic.SlackType`, `Logic.SlackType.Hom.hom`, `Logic.SlackType.Hom.mk'`,
`Logic.SlackType.compatible`, `Logic.SlackType.hom_ext`, `Logic.SlackType.interface`,
`Logic.SlackType.points`, `Logic.SlackType.tests` (from `Types/Types.lean`).

Core declarations used: `Sign`, `Sign.flip`, `Sign.flip_flip`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory MonoidalClosed Function Set Contraction.Logic
  Contraction.Logic.SlackType
open TranscendentalSyntax (Sign)

universe u

namespace Interface

variable {Sym : Type u} [Infinite Sym]

/-- The signs of `(R* ⊗ S*)*` are those of `R ⊗ S`: each sign is flipped twice. -/
theorem sign_dual_tensor_dual (R S : Interface Sym) :
    (fun a => ((R.dual.tensor S.dual).sign a).flip) = (R.tensor S).sign := by
  funext a
  show (Sum.elim (fun b => (R.sign b).flip) (fun b => (S.sign b).flip)
      ((Interface.ofEmbeddingEquiv (R.tensorPlace S)).symm a)).flip =
    Sum.elim R.sign S.sign ((Interface.ofEmbeddingEquiv (R.tensorPlace S)).symm a)
  generalize (Interface.ofEmbeddingEquiv (R.tensorPlace S)).symm a = t
  rcases t with b | b <;> exact TranscendentalSyntax.Sign.flip_flip _

/-- **`(R* ⊗ S*)* = R ⊗ S`**, for all interfaces, with or without common symbols: the tensor of
the duals has the symbols of `R ⊗ S`, as the copies of Definition 2.7 read only the symbols, and
its dual has the signs of `R ⊗ S`. -/
theorem dual_tensor_dual (R S : Interface Sym) : (R.dual.tensor S.dual).dual = R.tensor S := by
  show (⟨(R.tensor S).symbols, fun a => ((R.dual.tensor S.dual).sign a).flip⟩ : Interface Sym) =
    ⟨(R.tensor S).symbols, (R.tensor S).sign⟩
  congr 1
  exact sign_dual_tensor_dual R S

omit [Infinite Sym] in
/-- `∅* = ∅`: the empty interface is its own dual. -/
theorem dual_empty : (Interface.empty : Interface Sym).dual = Interface.empty := by
  show (⟨∅, _⟩ : Interface Sym) = ⟨∅, _⟩
  congr 1
  funext a
  exact absurd a.2 (Finset.notMem_empty _)

end Interface

namespace InterfaceProg

open ExecutionRules

variable {Sym : Type u} [Infinite Sym]

/-! ## `(R* ⊗ S*)* = R ⊗ S` and `I* = I` -/

/-- **`(R* ⊗ S*)* = R ⊗ S`** in the paper's own `Prog`, `Interface.dual_tensor_dual`. -/
theorem dual_tensor_dual (R S : InterfaceProg Sym) :
    ((R.dual ⊗ S.dual).dual : InterfaceProg Sym) = R ⊗ S :=
  Interface.dual_tensor_dual R S

/-- **`I* = I`** in the paper's own `Prog`, `Interface.dual_empty`. -/
theorem dual_tensorUnit :
    ((𝟙_ (InterfaceProg Sym)).dual : InterfaceProg Sym) = 𝟙_ (InterfaceProg Sym) :=
  Interface.dual_empty

/-- The identity `R ⊗ S = (R* ⊗ S*)*` keeps the series of a morphism out of `(R* ⊗ S*)*`. -/
theorem eqToHom_dual_tensor_dual_comp_series (R S : InterfaceProg Sym) {Z : InterfaceProg Sym}
    (g : ((R.dual ⊗ S.dual).dual : InterfaceProg Sym) ⟶ Z) :
    (eqToHom (dual_tensor_dual R S).symm ≫ g).hom.series = g.hom.series :=
  eqToHom_comp_hom_series (T := (R ⊗ S).symbols) (s := (R ⊗ S).sign)
    (s' := fun a => ((R.dual ⊗ S.dual).sign a).flip) (Interface.sign_dual_tensor_dual R S).symm
    (dual_tensor_dual R S).symm g

/-- The identity `(R* ⊗ S*)* = R ⊗ S` keeps the series of a morphism into `(R* ⊗ S*)*`. -/
theorem comp_eqToHom_dual_tensor_dual_series (R S : InterfaceProg Sym) {Z : InterfaceProg Sym}
    (g : Z ⟶ ((R.dual ⊗ S.dual).dual : InterfaceProg Sym)) :
    (g ≫ eqToHom (dual_tensor_dual R S)).hom.series = g.hom.series :=
  comp_eqToHom_hom_series (T := (R ⊗ S).symbols)
    (s := fun a => ((R.dual ⊗ S.dual).sign a).flip) (s' := (R ⊗ S).sign)
    (Interface.sign_dual_tensor_dual R S) (dual_tensor_dual R S) g

/-! ## Placements in the symbols of `R` and `S` -/

/-- The symbols of `R`, placed in those of `R` and `S`. -/
abbrev inlAt (R S : InterfaceProg Sym) : R.symbols ↪ R.symbols ⊕ S.symbols := Embedding.inl

/-- The symbols of `S`, placed in those of `R` and `S`. -/
abbrev inrAt (R S : InterfaceProg Sym) : S.symbols ↪ R.symbols ⊕ S.symbols := Embedding.inr

omit [Infinite Sym] in
/-- The two placements have disjoint images. -/
theorem inlAt_ne_inrAt (R S : InterfaceProg Sym) : ∀ a b, inlAt R S a ≠ inrAt R S b :=
  fun _ _ => Sum.inl_ne_inr

/-- The symbols of `R* ⊗ S*`, placed in those of `R` and `S`. -/
noncomputable abbrev dualTensorAt (R S : InterfaceProg Sym) :
    (R.dual ⊗ S.dual).symbols ↪ R.symbols ⊕ S.symbols :=
  tensorAt (R := R.dual) (S := S.dual) (inlAt R S) (inrAt R S) (inlAt_ne_inrAt R S)

/-- The symbols of `R ⊗ S`, placed in those of `R` and `S`. -/
noncomputable abbrev tensorAtSum (R S : InterfaceProg Sym) :
    (R ⊗ S).symbols ↪ R.symbols ⊕ S.symbols :=
  tensorAt (inlAt R S) (inrAt R S) (inlAt_ne_inrAt R S)

/-- A test `z` of `R* ⊗ S*`, read as a point of `(R* ⊗ S*)* = R ⊗ S`, has the series of `z`. -/
theorem relabel_pointAt_testPoint_comp_eqToHom (R S : InterfaceProg Sym)
    (z : R.dual ⊗ S.dual ⟶ 𝟙_ (InterfaceProg Sym)) :
    relabel (pointAt (tensorAtSum R S))
        (testPoint (R.dual ⊗ S.dual) z ≫ eqToHom (dual_tensor_dual R S)).hom.series =
      relabel (testAt (dualTensorAt R S)) z.hom.series :=
  (congrArg (fun σ => relabel (pointAt (tensorAtSum R S)) σ)
    (comp_eqToHom_dual_tensor_dual_series R S (testPoint (R.dual ⊗ S.dual) z))).trans
    (relabel_pointAt_testPoint (R := R.dual ⊗ S.dual) (dualTensorAt R S) z)

/-! ## Partial evaluations and sums through the duals -/

/-- **Partial evaluation commutes with the duals**, the left factor: for a test `z` of `R* ⊗ S*`
and a test `x` of `R`, the point `x ∘ z` of `S`, with `z` read as a point of `(R* ⊗ S*)* = R ⊗ S`,
is the test `z ∘ x` of `S*`, with `x` read as a point of `R*`: both have the series
`(x + z)_R`. -/
theorem pointTest_coevalLeft (R S : InterfaceProg Sym)
    (z : R.dual ⊗ S.dual ⟶ 𝟙_ (InterfaceProg Sym)) (x : R ⟶ 𝟙_ (InterfaceProg Sym)) :
    pointTest S (coevalLeft (testPoint (R.dual ⊗ S.dual) z ≫ eqToHom (dual_tensor_dual R S)) x) =
      evalLeft z (testPoint R x) := by
  apply InducedCategory.hom_ext
  apply Prog.hom_ext
  apply relabel_injective (testAt (inrAt R S))
  calc _ = relabel (pointAt (inrAt R S)) (coevalLeft (testPoint (R.dual ⊗ S.dual) z ≫
          eqToHom (dual_tensor_dual R S)) x).hom.series :=
        relabel_testAt_pointTest (R := S) (inrAt R S) _
    _ = execute (Set.range (inlAt R S)) (relabel (testAt (inlAt R S)) x.hom.series +
          relabel (pointAt (tensorAtSum R S))
            (testPoint (R.dual ⊗ S.dual) z ≫ eqToHom (dual_tensor_dual R S)).hom.series) :=
        relabel_coevalLeft (inlAt R S) (inrAt R S) (inlAt_ne_inrAt R S) _ x
    _ = execute (Set.range (inlAt R S))
          (relabel (pointAt (inlAt R S)) (testPoint R x).hom.series +
            relabel (testAt (dualTensorAt R S)) z.hom.series) :=
        congrArg (execute (Set.range (inlAt R S)))
          (congrArg₂ (· + ·) (relabel_pointAt_testPoint (inlAt R S) x).symm
            (relabel_pointAt_testPoint_comp_eqToHom R S z))
    _ = _ := (relabel_evalLeft (R := R.dual) (S := S.dual) (inlAt R S) (inrAt R S)
          (inlAt_ne_inrAt R S) z (testPoint R x)).symm

/-- **Partial evaluation commutes with the duals**, the right factor: for a test `z` of
`R* ⊗ S*` and a test `y` of `S`, the point `y ∘ z` of `R` is the test `y ∘ z` of `R*`. -/
theorem pointTest_coevalRight (R S : InterfaceProg Sym)
    (z : R.dual ⊗ S.dual ⟶ 𝟙_ (InterfaceProg Sym)) (y : S ⟶ 𝟙_ (InterfaceProg Sym)) :
    pointTest R (coevalRight (testPoint (R.dual ⊗ S.dual) z ≫ eqToHom (dual_tensor_dual R S)) y) =
      evalRight z (testPoint S y) := by
  apply InducedCategory.hom_ext
  apply Prog.hom_ext
  apply relabel_injective (testAt (inlAt R S))
  calc _ = relabel (pointAt (inlAt R S)) (coevalRight (testPoint (R.dual ⊗ S.dual) z ≫
          eqToHom (dual_tensor_dual R S)) y).hom.series :=
        relabel_testAt_pointTest (R := R) (inlAt R S) _
    _ = execute (Set.range (inrAt R S)) (relabel (testAt (inrAt R S)) y.hom.series +
          relabel (pointAt (tensorAtSum R S))
            (testPoint (R.dual ⊗ S.dual) z ≫ eqToHom (dual_tensor_dual R S)).hom.series) :=
        relabel_coevalRight (inlAt R S) (inrAt R S) (inlAt_ne_inrAt R S) _ y
    _ = execute (Set.range (inrAt R S))
          (relabel (pointAt (inrAt R S)) (testPoint S y).hom.series +
            relabel (testAt (dualTensorAt R S)) z.hom.series) :=
        congrArg (execute (Set.range (inrAt R S)))
          (congrArg₂ (· + ·) (relabel_pointAt_testPoint (inrAt R S) y).symm
            (relabel_pointAt_testPoint_comp_eqToHom R S z))
    _ = _ := (relabel_evalRight (R := R.dual) (S := S.dual) (inlAt R S) (inrAt R S)
          (inlAt_ne_inrAt R S) z (testPoint S y)).symm

/-- **The sum of two tests is the dual of the sum of the points with their series**: `x + y`,
for tests `x` of `R` and `y` of `S`, is the test of `(R* ⊗ S*)* = R ⊗ S` given by the point
`x + y` of `R* ⊗ S*`. -/
theorem eqToHom_comp_pointTest_sumOfPoints (R S : InterfaceProg Sym)
    (x : R ⟶ 𝟙_ (InterfaceProg Sym)) (y : S ⟶ 𝟙_ (InterfaceProg Sym)) :
    eqToHom (dual_tensor_dual R S).symm ≫
        pointTest (R.dual ⊗ S.dual) (sumOfPoints (testPoint R x) (testPoint S y)) =
      sumOfTests x y := by
  apply InducedCategory.hom_ext
  apply Prog.hom_ext
  refine (eqToHom_dual_tensor_dual_comp_series R S _).trans ?_
  apply relabel_injective (testAt (dualTensorAt R S))
  calc _ = relabel (pointAt (dualTensorAt R S))
          (sumOfPoints (testPoint R x) (testPoint S y)).hom.series :=
        relabel_testAt_pointTest (R := R.dual ⊗ S.dual) (dualTensorAt R S) _
    _ = relabel (pointAt (inlAt R S)) (testPoint R x).hom.series +
          relabel (pointAt (inrAt R S)) (testPoint S y).hom.series :=
        relabel_sumOfPoints (R := R.dual) (S := S.dual) (inlAt R S) (inrAt R S)
          (inlAt_ne_inrAt R S) (testPoint R x) (testPoint S y)
    _ = relabel (testAt (inlAt R S)) x.hom.series + relabel (testAt (inrAt R S)) y.hom.series :=
        congrArg₂ (· + ·) (relabel_pointAt_testPoint (inlAt R S) x)
          (relabel_pointAt_testPoint (inrAt R S) y)
    _ = relabel (testAt (tensorAtSum R S)) (sumOfTests x y).hom.series :=
        (relabel_sumOfTests (inlAt R S) (inrAt R S) (inlAt_ne_inrAt R S) x y).symm
    _ = _ := rfl

/-- The test of `(R* ⊗ S*)*` given by the point `x + y` of `R* ⊗ S*` is the sum `x + y`, read on
`(R* ⊗ S*)* = R ⊗ S`. -/
theorem pointTest_sumOfPoints (R S : InterfaceProg Sym)
    (x : R ⟶ 𝟙_ (InterfaceProg Sym)) (y : S ⟶ 𝟙_ (InterfaceProg Sym)) :
    pointTest (R.dual ⊗ S.dual) (sumOfPoints (testPoint R x) (testPoint S y)) =
      eqToHom (dual_tensor_dual R S) ≫ sumOfTests x y := by
  rw [← eqToHom_comp_pointTest_sumOfPoints, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The test of `R* ⊗ S*` with the series of a point `p` of `R ⊗ S = (R* ⊗ S*)*`. -/
noncomputable def pointDualTest (R S : InterfaceProg Sym)
    (p : 𝟙_ (InterfaceProg Sym) ⟶ R ⊗ S) : R.dual ⊗ S.dual ⟶ 𝟙_ (InterfaceProg Sym) :=
  (testPoint (R.dual ⊗ S.dual)).symm (p ≫ eqToHom (dual_tensor_dual R S).symm)

/-- `pointDualTest R S p`, read as a point of `(R* ⊗ S*)*`, is `p`. -/
theorem testPoint_pointDualTest (R S : InterfaceProg Sym) (p : 𝟙_ (InterfaceProg Sym) ⟶ R ⊗ S) :
    testPoint (R.dual ⊗ S.dual) (pointDualTest R S p) = p ≫ eqToHom (dual_tensor_dual R S).symm :=
  Equiv.apply_symm_apply _ _

/-- `pointDualTest R S p`, read as a point of `(R* ⊗ S*)* = R ⊗ S`, is `p`. -/
theorem testPoint_pointDualTest_comp (R S : InterfaceProg Sym)
    (p : 𝟙_ (InterfaceProg Sym) ⟶ R ⊗ S) :
    testPoint (R.dual ⊗ S.dual) (pointDualTest R S p) ≫ eqToHom (dual_tensor_dual R S) = p :=
  calc testPoint (R.dual ⊗ S.dual) (pointDualTest R S p) ≫ eqToHom (dual_tensor_dual R S)
      = (p ≫ eqToHom (dual_tensor_dual R S).symm) ≫ eqToHom (dual_tensor_dual R S) :=
        congrArg (· ≫ eqToHom (dual_tensor_dual R S)) (testPoint_pointDualTest R S p)
    _ = p := by simp

/-- For a point `p` of `R ⊗ S` and a test `x` of `R`, the test `(p as a test of R* ⊗ S*) ∘ x` of
`S*`, with `x` read as a point of `R*`, is the point `x ∘ p` of `S`, read as a test of `S*`. -/
theorem evalLeft_pointDualTest (R S : InterfaceProg Sym) (p : 𝟙_ (InterfaceProg Sym) ⟶ R ⊗ S)
    (x : R ⟶ 𝟙_ (InterfaceProg Sym)) :
    evalLeft (pointDualTest R S p) (testPoint R x) = pointTest S (coevalLeft p x) :=
  (pointTest_coevalLeft R S (pointDualTest R S p) x).symm.trans
    (congrArg (fun w => pointTest S (coevalLeft w x)) (testPoint_pointDualTest_comp R S p))

/-- For a point `p` of `R ⊗ S` and a test `y` of `S`, the test `y ∘ (p as a test of R* ⊗ S*)`
of `R*` is the point `y ∘ p` of `R`, read as a test of `R*`. -/
theorem evalRight_pointDualTest (R S : InterfaceProg Sym) (p : 𝟙_ (InterfaceProg Sym) ⟶ R ⊗ S)
    (y : S ⟶ 𝟙_ (InterfaceProg Sym)) :
    evalRight (pointDualTest R S p) (testPoint S y) = pointTest R (coevalRight p y) :=
  (pointTest_coevalRight R S (pointDualTest R S p) y).symm.trans
    (congrArg (fun w => pointTest R (coevalRight w y)) (testPoint_pointDualTest_comp R S p))

/-! ## Scalars on `I = I*` -/

omit [Infinite Sym] in
/-- Swapping the two empty sets of ports is the identity on series. -/
theorem relabel_sumComm_empty
    (σ : SortedSeries Sym ((Interface.empty : Interface Sym).symbols ⊕
      (Interface.empty : Interface Sym).symbols)) :
    relabel (Equiv.sumComm (Interface.empty : Interface Sym).symbols
      (Interface.empty : Interface Sym).symbols).toEmbedding σ = σ :=
  (relabel_congr (fun w => by rcases w with a | a <;> exact isEmptyElim a) σ).trans
    (relabel_refl σ)

/-- A scalar, read as a test of `I`, is the same scalar as a point of `I* = I`. -/
theorem testPoint_tensorUnit (s : 𝟙_ (InterfaceProg Sym) ⟶ 𝟙_ (InterfaceProg Sym)) :
    testPoint (𝟙_ (InterfaceProg Sym)) s = s ≫ eqToHom dual_tensorUnit.symm := by
  apply InducedCategory.hom_ext
  apply Prog.hom_ext
  exact (testPoint_hom_series _ s).trans ((relabel_sumComm_empty _).trans
    (comp_eqToHom_hom_series (T := ∅) (s := (Interface.empty : Interface Sym).sign)
      (s' := fun a => ((Interface.empty : Interface Sym).sign a).flip)
      (funext fun a => elim_empty a) dual_tensorUnit.symm s).symm)

/-- A scalar, read as a point of `I`, is the same scalar as a test of `I* = I`. -/
theorem pointTest_tensorUnit (s : 𝟙_ (InterfaceProg Sym) ⟶ 𝟙_ (InterfaceProg Sym)) :
    pointTest (𝟙_ (InterfaceProg Sym)) s = eqToHom dual_tensorUnit ≫ s := by
  apply InducedCategory.hom_ext
  apply Prog.hom_ext
  exact (pointTest_hom_series _ s).trans ((relabel_sumComm_empty _).trans
    (eqToHom_comp_hom_series (T := ∅)
      (s := fun a => ((Interface.empty : Interface Sym).sign a).flip)
      (s' := (Interface.empty : Interface Sym).sign)
      (funext fun a => elim_empty a) dual_tensorUnit s).symm)

/-- A scalar, read as a point of `I*` and then on `I* = I`, is the scalar. -/
theorem testPoint_tensorUnit_comp (s : 𝟙_ (InterfaceProg Sym) ⟶ 𝟙_ (InterfaceProg Sym)) :
    testPoint (𝟙_ (InterfaceProg Sym)) s ≫ eqToHom dual_tensorUnit = s := by
  apply InducedCategory.hom_ext
  apply Prog.hom_ext
  exact (comp_eqToHom_hom_series (T := ∅)
      (s := fun a => ((Interface.empty : Interface Sym).sign a).flip)
      (s' := (Interface.empty : Interface Sym).sign)
      (funext fun a => elim_empty a) dual_tensorUnit (testPoint _ s)).trans
    ((testPoint_hom_series _ s).trans (relabel_sumComm_empty _))

/-- A scalar, read as a test of `I*` on `I = I*`, is the scalar. -/
theorem eqToHom_comp_pointTest_tensorUnit
    (s : 𝟙_ (InterfaceProg Sym) ⟶ 𝟙_ (InterfaceProg Sym)) :
    eqToHom dual_tensorUnit.symm ≫ pointTest (𝟙_ (InterfaceProg Sym)) s = s := by
  apply InducedCategory.hom_ext
  apply Prog.hom_ext
  exact (eqToHom_comp_hom_series (T := ∅) (s := (Interface.empty : Interface Sym).sign)
      (s' := fun a => ((Interface.empty : Interface Sym).sign a).flip)
      (funext fun a => elim_empty a) dual_tensorUnit.symm (pointTest _ s)).trans
    ((pointTest_hom_series _ s).trans (relabel_sumComm_empty _))

/-! ## The par of `A*` and `B` is the internal hom -/

/-- The cap after a point `u` of `R`, at the factor `R*` of a point `g` of `R* ⊗ S`, is the point
`u`, then `g` in `R ⊗ R* ⊗ S`, then the cap. -/
theorem comp_cap_whiskerRight {R S : InterfaceProg Sym}
    (g : 𝟙_ (InterfaceProg Sym) ⟶ R.dual ⊗ S) (u : 𝟙_ (InterfaceProg Sym) ⟶ R) :
    g ≫ ((λ_ R.dual).inv ≫ u ▷ R.dual ≫ ε_ R.dual R) ▷ S ≫ (λ_ S).hom =
      u ≫ (ρ_ R).inv ≫ R ◁ g ≫ R ◁ 𝟙 (R.dual ⊗ S) ≫ (α_ R R.dual S).inv ≫
        ε_ R.dual R ▷ S ≫ (λ_ S).hom := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  monoidal

/-- For a point `g` of `R ⊸ S = R* ⊗ S` and a point `u` of `R`, read as a test of `R*`, the point
`u ∘ g` of `S` is the point `u` followed by the morphism that `g` names. -/
theorem coevalLeft_pointTest {R S : InterfaceProg Sym}
    (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj S) (u : 𝟙_ (InterfaceProg Sym) ⟶ R) :
    coevalLeft (R := R.dual) (S := S) g (pointTest R u) = u ≫ pointHom g := by
  rw [← cap_point R u]
  unfold coevalLeft pointHom
  rw [uncurry_eq]
  change (g : 𝟙_ (InterfaceProg Sym) ⟶ R.dual ⊗ S) ≫
      ((λ_ R.dual).inv ≫ u ▷ R.dual ≫ ε_ R.dual R) ▷ S ≫ (λ_ S).hom =
    u ≫ (ρ_ R).inv ≫ R ◁ (g : 𝟙_ (InterfaceProg Sym) ⟶ R.dual ⊗ S) ≫
      (tensorLeftHomEquiv (R.dual ⊗ S) R.dual R S).symm (𝟙 _)
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  exact comp_cap_whiskerRight g u

/-- For a point `g` of `R ⊸ S = R* ⊗ S` and a test `y` of `S`, the point `y ∘ g` of `R*` is the
test of `R` given by the morphism that `g` names followed by `y`, read as a point of `R*`. -/
theorem coevalRight_eq_testPoint {R S : InterfaceProg Sym}
    (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj S) (y : S ⟶ 𝟙_ (InterfaceProg Sym)) :
    coevalRight (R := R.dual) (S := S) g y = testPoint R (pointHom g ≫ y) := by
  have h : coevalRight (R := R.dual) (S := S) g y =
      (g ≫ (ihom R).map y) ≫ (ihomUnitIso R).hom :=
    (Category.assoc g ((ihom R).map y) (ihomUnitIso R).hom).symm
  rw [h, comp_ihomUnitIso_hom]
  unfold pointHom
  simp only [uncurry_natural_right, Category.assoc]

/-- For a point `u` of `R`, read as a test of `R*`, and a test `y` of `S`, the sum is the test
`u + y` of the internal hom `R ⊸ S = R* ⊗ S`. -/
theorem sumOfTests_pointTest {R S : InterfaceProg Sym} (u : 𝟙_ (InterfaceProg Sym) ⟶ R)
    (y : S ⟶ 𝟙_ (InterfaceProg Sym)) :
    sumOfTests (pointTest R u) y = evalTest (S := S) u y := by
  rw [← cap_point R u]
  unfold sumOfTests evalTest
  change ((λ_ R.dual).inv ≫ u ▷ R.dual ≫ ε_ R.dual R ⊗ₘ y) ≫ (λ_ (𝟙_ (InterfaceProg Sym))).hom =
    (λ_ (R.dual ⊗ S)).inv ≫ u ▷ (R.dual ⊗ S) ≫
      (tensorLeftHomEquiv (R.dual ⊗ S) R.dual R S).symm (𝟙 _) ≫ y
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, tensorHom_def]
  monoidal

variable (q : Focus (𝟙_ (InterfaceProg Sym)) (𝟙_ (InterfaceProg Sym)))

/-- **The par of `A*` and `B` is the internal hom `A ⊸ B`** (Paper III at main 34894def,
Proposition 4.10(1), LOG-037), as slack types on `R* ⊗ S`: the points of the par, the points `g`
with `V(x ∘ g)` for every test `x` of `A*` and `X(y ∘ g)` for every test `y` of `B`, are the
points that name maps `A ⟶ B`, and its tests, the sums of a point of `A` and a test of `B`, are
the tests `u + y` of the internal hom. -/
theorem par_dualType_eq_linearHom (A B : SlackType q) :
    SlackType.par (dualType q A) B = linearHom A B := by
  have hp : (SlackType.par (dualType q A) B).points = (linearHom A B).points := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu => ?_, fun y hy => ?_⟩
      · exact (congrArg (· ∈ B.points)
          (coevalLeft_pointTest (R := A.interface) (S := B.interface) g u)).mp
          (h1 _ ⟨u, hu, rfl⟩)
      · obtain ⟨x, hx, hxe⟩ := h2 y hy
        exact (congrArg (· ∈ A.tests) ((testPoint A.interface).injective
          (hxe.trans (coevalRight_eq_testPoint (R := A.interface) (S := B.interface) g y)))).mp
          hx
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun y hy => ⟨_, h2 hy,
        (coevalRight_eq_testPoint (R := A.interface) (S := B.interface) g y).symm⟩⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (congrArg (· ∈ B.points)
        (coevalLeft_pointTest (R := A.interface) (S := B.interface) g u)).mpr (h1 hu)
  have ht : (SlackType.par (dualType q A) B).tests = (linearHom A B).tests := by
    show testSums (pointTest A.interface '' A.points) B.tests = image2 evalTest A.points B.tests
    rw [testSums, image2_image_left]
    exact image2_congr fun u _ y _ => sumOfTests_pointTest u y
  change (⟨A.interface.dual ⊗ B.interface, (SlackType.par (dualType q A) B).points,
      (SlackType.par (dualType q A) B).tests, (SlackType.par (dualType q A) B).compatible⟩ :
      SlackType q) =
    ⟨A.interface.dual ⊗ B.interface, (linearHom A B).points, (linearHom A B).tests,
      (linearHom A B).compatible⟩
  congr 1

/-- **The interval par of `A*` and `B` is the internal hom `clt(A ⊸ B)`** (Paper III at main
34894def, Theorem 4.11(2), LOG-038), as interval types on `R* ⊗ S`. -/
theorem intervalPar_dualType_eq_intervalHom (A B : SlackType q) :
    intervalPar (dualType q A) B = intervalHom A B :=
  congrArg (closeTestsObj q) (par_dualType_eq_linearHom q A B)

/-! ## The par is the dual of the tensor of the duals -/

/-- **`A ⅋s B = (A* ⊗s B*)*`** (Paper III at main 34894def, Definition 4.9, LOG-036, as
Proposition 4.10, LOG-037, uses it), along `R ⊗ S = (R* ⊗ S*)*`: the identity of `R ⊗ S` is an
isomorphism of slack types from the par, which Lean defines without duals, to the dual of the
tensor of the duals. -/
noncomputable def parDualIso (A B : SlackType q) :
    SlackType.par A B ≅ dualType q (SlackType.tensor (dualType q A) (dualType q B)) where
  hom := SlackType.Hom.mk' (eqToHom (dual_tensor_dual A.interface B.interface).symm) ⟨by
      intro p hp
      refine ⟨pointDualTest A.interface B.interface p, ⟨?_, ?_⟩,
        testPoint_pointDualTest A.interface B.interface p⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, hp.1 x hx, (evalLeft_pointDualTest A.interface B.interface p x).symm⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨_, hp.2 y hy, (evalRight_pointDualTest A.interface B.interface p y).symm⟩, by
      rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, (eqToHom_comp_pointTest_sumOfPoints A.interface B.interface x y).symm⟩⟩
  inv := SlackType.Hom.mk' (eqToHom (dual_tensor_dual A.interface B.interface)) ⟨by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨v, hv, hve⟩ := hz.1 _ ⟨x, hx, rfl⟩
        exact (congrArg (· ∈ B.points) ((pointTest B.interface).injective
          (hve.trans (pointTest_coevalLeft A.interface B.interface z x).symm))).mp hv
      · obtain ⟨u, hu, hue⟩ := hz.2 _ ⟨y, hy, rfl⟩
        exact (congrArg (· ∈ A.points) ((pointTest A.interface).injective
          (hue.trans (pointTest_coevalRight A.interface B.interface z y).symm))).mp hu, by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨sumOfPoints (testPoint A.interface x) (testPoint B.interface y),
        ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩,
        pointTest_sumOfPoints A.interface B.interface x y⟩⟩
  hom_inv_id := SlackType.hom_ext (by
    show eqToHom (dual_tensor_dual A.interface B.interface).symm ≫
      eqToHom (dual_tensor_dual A.interface B.interface) = 𝟙 (A.interface ⊗ B.interface)
    simp)
  inv_hom_id := SlackType.hom_ext (by
    show eqToHom (dual_tensor_dual A.interface B.interface) ≫
      eqToHom (dual_tensor_dual A.interface B.interface).symm =
        𝟙 ((A.interface.dual ⊗ B.interface.dual).dual : InterfaceProg Sym)
    simp)

/-- **The unit of the slack par is the dual of the unit of the slack tensor**, `⊥s = 1s*`
(Paper III at main 34894def, Definition 4.9, LOG-036, as Proposition 4.10, LOG-037, uses it),
along `I = I*`. -/
noncomputable def slackParUnitDualIso : slackParUnit q ≅ dualType q (SlackType.tensorUnit q) where
  hom := SlackType.Hom.mk' (eqToHom dual_tensorUnit.symm)
    ⟨fun s hs => ⟨s, hs, testPoint_tensorUnit s⟩, by
      rintro _ ⟨_, rfl, rfl⟩
      exact eqToHom_comp_pointTest_tensorUnit _⟩
  inv := SlackType.Hom.mk' (eqToHom dual_tensorUnit) ⟨by
      rintro _ ⟨s, hs, rfl⟩
      exact (congrArg (· ∈ q.accepted) (testPoint_tensorUnit_comp s)).mpr hs, by
      rintro _ rfl
      exact ⟨𝟙 _, rfl, pointTest_tensorUnit _⟩⟩
  hom_inv_id := SlackType.hom_ext (by
    show eqToHom dual_tensorUnit.symm ≫ eqToHom dual_tensorUnit = 𝟙 (𝟙_ (InterfaceProg Sym))
    simp)
  inv_hom_id := SlackType.hom_ext (by
    show eqToHom dual_tensorUnit ≫ eqToHom dual_tensorUnit.symm =
      𝟙 ((𝟙_ (InterfaceProg Sym)).dual : InterfaceProg Sym)
    simp)

/-- The dual of `clp(A)` is `clt(A*)`, `(clp A)* = clt(A*)`, as the proof of Proposition 4.6
(LOG-033) of Paper III at main 34894def reads it: the closure of the points of `A` is the
closure of the tests of `A*`, the same series. -/
theorem dualType_closePointsObj (A : SlackType q) :
    dualType q (closePointsObj q A) = closeTestsObj q (dualType q A) := by
  have h : pointTest A.interface '' q.closure A.points =
      q.testClosure (pointTest A.interface '' A.points) := by
    rw [Focus.closure_eq_testPolar, ← polar_image_testPoint, ← testPolar_image_pointTest,
      Focus.testClosure_eq_polar]
  change (⟨A.interface.dual, testPoint A.interface '' A.tests,
      pointTest A.interface '' q.closure A.points,
      (dualType q (closePointsObj q A)).compatible⟩ : SlackType q) =
    ⟨A.interface.dual, testPoint A.interface '' A.tests,
      q.testClosure (pointTest A.interface '' A.points),
      (closeTestsObj q (dualType q A)).compatible⟩
  congr 1

/-- **`A ⅋ B = (A* ⊗ B*)*` for interval types** (Paper III at main 34894def, Definition 4.9,
LOG-036, as Theorem 4.11, LOG-038, uses it): the interval par `clt(A ⅋s B)` is isomorphic to
the dual of the interval tensor of the duals, along `R ⊗ S = (R* ⊗ S*)*`. -/
noncomputable def intervalParDualIso (A B : SlackType q) :
    intervalPar A B ≅ dualType q (intervalTensor (dualType q A) (dualType q B)) :=
  ((closeTests q ⋙ (HasClosedTests q).ι).mapIso (parDualIso q A B)).trans
    (eqToIso (dualType_closePointsObj q (SlackType.tensor (dualType q A) (dualType q B))).symm)

/-- **The unit of the interval par is the dual of the unit of the interval tensor**, `⊥ = 1*`
(Paper III at main 34894def, Definition 4.9, LOG-036, as Theorem 4.11, LOG-038, uses it),
along `I = I*`: `(I, q, Stab(q))` and `(I, pol(q), q)*`, as `pol(q) = Stab(q)` on the tests of
`I`, the scalars commuting. -/
noncomputable def parUnitDualIso : parUnit q ≅ dualType q (intervalUnit q) where
  hom := SlackType.Hom.mk' (eqToHom dual_tensorUnit.symm)
    ⟨fun s hs => ⟨s, hs, testPoint_tensorUnit s⟩, by
      rintro _ ⟨c, hc, rfl⟩
      have hc' : c ∈ q.absorbed :=
        (congrArg (c ∈ ·) (q.testPolar_accepted_of_comm comp_comm)).mp hc
      exact (congrArg (· ∈ q.absorbed) (eqToHom_comp_pointTest_tensorUnit c)).mpr hc'⟩
  inv := SlackType.Hom.mk' (eqToHom dual_tensorUnit) ⟨by
      rintro _ ⟨s, hs, rfl⟩
      exact (congrArg (· ∈ q.accepted) (testPoint_tensorUnit_comp s)).mpr hs,
    fun c hc => ⟨c, (congrArg (c ∈ ·) (q.testPolar_accepted_of_comm comp_comm)).mpr hc,
      pointTest_tensorUnit c⟩⟩
  hom_inv_id := SlackType.hom_ext (by
    show eqToHom dual_tensorUnit.symm ≫ eqToHom dual_tensorUnit = 𝟙 (𝟙_ (InterfaceProg Sym))
    simp)
  inv_hom_id := SlackType.hom_ext (by
    show eqToHom dual_tensorUnit ≫ eqToHom dual_tensorUnit.symm =
      𝟙 ((𝟙_ (InterfaceProg Sym)).dual : InterfaceProg Sym)
    simp)

end InterfaceProg

end Contraction.AtOne
