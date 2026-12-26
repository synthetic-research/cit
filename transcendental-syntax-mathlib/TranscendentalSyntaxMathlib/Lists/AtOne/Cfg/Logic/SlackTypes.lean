import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Evaluations
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.ProductModel
import TranscendentalSyntaxMathlib.Types.Monoidal
import TranscendentalSyntaxMathlib.Types.Par
import TranscendentalSyntaxMathlib.UniformPoints.Slack

/-!
# The slack types of formulas in one set of symbols are slack types over Cfg

Paper III (Logic) at main 556a49f3, Definition 8.13 (LOG-453) and Proposition 8.15(1) (LOG-455),
for unit-free multiplicative formulas. `UniformPoints/Slack.lean` reads the slack tensor and par
of Definition 8.13 in one set of symbols `Sym`, over any model of the rules of execution, as the
proof of Theorem 8.29 (LOG-468) does. This module shows that, in the model of the series under
the product (`ProductModel.lean`), these are the slack tensor and par of `Types/`
(`Contraction.Logic.SlackType.tensor`, `Contraction.Logic.SlackType.par`) over Cfg of the
calculus (`CalculusCfg Sym`, equivalent to Paper III's `Cfg` by `InterfaceCfg.equivalence`),
read in `Sym`.

* **Reading in the model** (`CalculusCfg.pointSeries`, `CalculusCfg.testSeries`): a point
  `I ⟶ P` or a test `P ⟶ I`, read in `Sym` along a placement `j` of the ports of `P` that
  carries the signs `t`, is a series that lies on `Set.range j` with the signs `t`, or with the
  opposite signs (`CalculusCfg.liesOn_pointSeries`, `CalculusCfg.liesOn_testSeries`), and every
  such series is one (`CalculusCfg.exists_pointSeries`, `CalculusCfg.exists_testSeries`). A
  predicate `q` on the series gives the focus `CalculusCfg.scalarFocus q` on the scalars; the
  outcome of a point against a test is the execution of their sum
  (`CalculusCfg.scalarFocus_comp_iff`). The sums of points and of tests are sums in the model, and
  the four partial evaluations are executions (`CalculusCfg.pointSeries_sumOfPoints`, ...,
  `CalculusCfg.pointSeries_coevalRight`), by `Lists/AtOne/Cfg/Evaluations.lean`.
* **The types of formulas over Cfg** (`CalculusCfg.formulaType`): for an interpretation `T` by
  slack types in one set of symbols (`UniformPoints.SlackInterpretation`), the type of a leaf
  `a` is on one port with the sign `s a`, with the points and tests of `T` at `a`
  (`CalculusCfg.leafType`, slack by `SlackInterpretation.meet_leaf`), and the type of `G ⊗ H` and
  of `G ⅋ H` is the slack tensor and the slack par of `Types/` of the types of `G` and `H`. Each
  port is at its leaf (`CalculusCfg.formulaPlacement`, for distinct leaves).
* **The agreement** (`CalculusCfg.mem_formulaType_iff`, `CalculusCfg.image_formulaType_points`,
  `CalculusCfg.image_formulaType_tests`): for a formula with distinct leaves, the points and the
  tests of its type over Cfg, read in `Sym`, are the points and the tests of the formula in `T`,
  `SlackInterpretation.points` and `SlackInterpretation.tests`. So the types of formulas that the
  soundness theorems of `UniformPoints/SlackSoundness.lean` use are slack types over Cfg of the
  calculus, objects of the star-autonomous category of Proposition 8.15(1)
  (`CalculusCfg.slackStarAutonomous`, in `StarAutonomy.lean`), the type of `G ⊗ H` the tensor of
  that category (`CalculusCfg.formulaType_tensor`), and their compatibility gives
  `SlackInterpretation.meet` again (`CalculusCfg.meet_of_formulaType`). The general readings of
  the slack tensor and par are `CalculusCfg.mem_tensor_points_iff`,
  `CalculusCfg.mem_tensor_tests_iff`, `CalculusCfg.mem_par_points_iff` and
  `CalculusCfg.mem_par_tests_iff`, for any two slack types placed in disjoint symbols.

The placement of a formula is that of `Formula.placement` of `Lists/AtOne/Logic/ProgPolars.lean`,
for the interfaces of Prog of the calculus, here for those of the types over Cfg.

Package declarations used: `SlackType`, `SlackType.tensor`, `SlackType.par`,
`SlackType.monoidalCategory`, `tensorTests`,
`parPoints`, `pointSums`, `testSums`, `sumOfPoints`, `sumOfTests`, `evalLeft`, `evalRight`,
`coevalLeft`, `coevalRight`, `Focus`, `Focus.testPolar` (`Types/`); `Prog.pointIn`,
`Prog.testIn`, `Prog.scalarIn`, `Prog.tensorIn`, `Prog.range_tensorIn`, `Prog.tensorIn_sign`
(`Lists/AtOne/Prog/Evaluations.lean`); `CalculusCfg.toSym`, `CalculusCfg.toSym_injective`,
`CalculusCfg.toSym_sumOfPoints`, `CalculusCfg.toSym_sumOfTests`, `CalculusCfg.toSym_comp_scalar`,
`CalculusCfg.toSym_evalLeft`, `CalculusCfg.toSym_evalRight`, `CalculusCfg.toSym_coevalLeft`,
`CalculusCfg.toSym_coevalRight`, `CalculusCfg.toSym_liesOn`, `CalculusCfg.exists_toSym`
(`Lists/AtOne/Cfg/`); `CfgSeries.instOneSetExecution` (`ProductModel.lean`);
`SlackInterpretation`, `SlackInterpretation.points`, `SlackInterpretation.tests`,
`SlackInterpretation.liesOn_of_mem_points`, `SlackInterpretation.liesOn_of_mem_tests`,
`mapsOn` (`UniformPoints/Slack.lean`); `Formula`, `Formula.leaves`, `Formula.DistinctLeaves`
(`ProofNets/`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open CategoryTheory MonoidalCategory Contraction.Logic
open Contraction.Logic.Prog (pointIn testIn scalarIn tensorIn range_tensorIn tensorIn_sign)
open Contraction.UniformPoints (SlackInterpretation LiesOn flipSigns)
open Contraction.UniformPoints.OneSetExecution (execute)
open scoped Pointwise

universe u

namespace CalculusCfg

variable {Sym : Type u}

/-! ## Points, tests and scalars in the model -/

section Model

variable {P R S : CalculusCfg Sym}

/-- A point `I ⟶ P` of Cfg of the calculus, read in `Sym` along a placement `j` of the ports of
`P`, as a series of the model under the product. -/
noncomputable def pointSeries (j : P.ports ↪ Sym) (u : 𝟙_ (CalculusCfg Sym) ⟶ P) :
    Additive (CfgSeries Sym) :=
  Additive.ofMul (toSym (pointIn j) u)

/-- A test `P ⟶ I`, read in `Sym` along a placement `j` of the ports of `P`. -/
noncomputable def testSeries (j : P.ports ↪ Sym) (x : P ⟶ 𝟙_ (CalculusCfg Sym)) :
    Additive (CfgSeries Sym) :=
  Additive.ofMul (toSym (testIn j) x)

/-- **The focus on the scalars of Cfg of the calculus given by a predicate on the series**: it
accepts a scalar when the predicate accepts the scalar read in `Sym`. -/
def scalarFocus (q : Additive (CfgSeries Sym) → Prop) :
    Focus (𝟙_ (CalculusCfg Sym)) (𝟙_ (CalculusCfg Sym)) :=
  fun c => q (Additive.ofMul (toSym scalarIn c))

/-- **The outcome is an execution in the model**: the focus accepts the outcome of a point `u`
against a test `x` of `P` when `q` accepts `(u + x)_P`. -/
theorem scalarFocus_comp_iff (q : Additive (CfgSeries Sym) → Prop) (j : P.ports ↪ Sym)
    (u : 𝟙_ (CalculusCfg Sym) ⟶ P) (x : P ⟶ 𝟙_ (CalculusCfg Sym)) :
    scalarFocus q (u ≫ x) ↔ q (execute (Set.range j) (pointSeries j u + testSeries j x)) := by
  unfold scalarFocus
  rw [toSym_comp_scalar j]
  rfl

theorem pointSeries_injective (j : P.ports ↪ Sym) : Function.Injective (pointSeries j) :=
  fun _ _ h => toSym_injective _ (Additive.ofMul.injective h)

theorem testSeries_injective (j : P.ports ↪ Sym) : Function.Injective (testSeries j) :=
  fun _ _ h => toSym_injective _ (Additive.ofMul.injective h)

variable {j : P.ports ↪ Sym} {t : Sym → Sign}

/-- A point of `P`, read in `Sym`, lies on the symbols of `P` with the signs `t`. -/
theorem liesOn_pointSeries (hj : ∀ a, P.sign a = t (j a)) (u : 𝟙_ (CalculusCfg Sym) ⟶ P) :
    LiesOn (pointSeries j u) t (Set.range j) := by
  rintro a e ⟨E, hE, ha⟩
  obtain ⟨x, hx, hs⟩ := toSym_liesOn (pointIn j) u E hE (e, a) ha
  rcases x with x | b
  · exact PEmpty.elim x
  · exact ⟨⟨b, hx⟩, hs.trans ((hj b).trans (congrArg t hx))⟩

/-- A test of `P`, read in `Sym`, lies on the symbols of `P` with the opposite signs. -/
theorem liesOn_testSeries (hj : ∀ a, P.sign a = t (j a)) (x : P ⟶ 𝟙_ (CalculusCfg Sym)) :
    LiesOn (testSeries j x) (flipSigns t) (Set.range j) := by
  rintro a e ⟨E, hE, ha⟩
  obtain ⟨y, hy, hs⟩ := toSym_liesOn (testIn j) x E hE (e, a) ha
  rcases y with b | y
  · exact ⟨⟨b, hy⟩, hs.trans (congrArg Sign.flip ((hj b).trans (congrArg t hy)))⟩
  · exact PEmpty.elim y

/-- **Every series on the symbols of `P` with the signs `t` is a point of `P`**, read in
`Sym`. -/
theorem exists_pointSeries (hj : ∀ a, P.sign a = t (j a)) {σ : Additive (CfgSeries Sym)}
    (hσ : LiesOn σ t (Set.range j)) : ∃ u, pointSeries j u = σ := by
  obtain ⟨u, hu⟩ := exists_toSym (pointIn j) (σ := Additive.toMul σ) fun E hE p hp => by
    obtain ⟨⟨b, hb⟩, hs⟩ := hσ p.2 p.1 ⟨E, hE, hp⟩
    exact ⟨Sum.inr b, hb, hs.trans ((congrArg t hb).symm.trans (hj b).symm)⟩
  exact ⟨u, congrArg Additive.ofMul hu⟩

/-- **Every series on the symbols of `P` with the opposite signs is a test of `P`**, read in
`Sym`. -/
theorem exists_testSeries (hj : ∀ a, P.sign a = t (j a)) {σ : Additive (CfgSeries Sym)}
    (hσ : LiesOn σ (flipSigns t) (Set.range j)) : ∃ x, testSeries j x = σ := by
  obtain ⟨x, hx⟩ := exists_toSym (testIn j) (σ := Additive.toMul σ) fun E hE p hp => by
    obtain ⟨⟨b, hb⟩, hs⟩ := hσ p.2 p.1 ⟨E, hE, hp⟩
    exact ⟨Sum.inl b, hb,
      hs.trans (congrArg Sign.flip ((congrArg t hb).symm.trans (hj b).symm))⟩
  exact ⟨x, congrArg Additive.ofMul hx⟩

end Model

/-! ## Sums and partial evaluations in the model -/

section Evaluations

variable {R S : CalculusCfg Sym} (j : R.ports ↪ Sym) (j' : S.ports ↪ Sym)
  (h : ∀ a b, j a ≠ j' b)

/-- The sum of points `u + v` of `Types/` is the sum of their series. -/
theorem pointSeries_sumOfPoints (u : 𝟙_ (CalculusCfg Sym) ⟶ R) (v : 𝟙_ (CalculusCfg Sym) ⟶ S) :
    pointSeries (tensorIn j j' h) (sumOfPoints u v) = pointSeries j u + pointSeries j' v :=
  congrArg Additive.ofMul (toSym_sumOfPoints j j' h u v)

/-- The sum of tests `x + y` of `Types/` is the sum of their series. -/
theorem testSeries_sumOfTests (x : R ⟶ 𝟙_ (CalculusCfg Sym)) (y : S ⟶ 𝟙_ (CalculusCfg Sym)) :
    testSeries (tensorIn j j' h) (sumOfTests x y) = testSeries j x + testSeries j' y :=
  congrArg Additive.ofMul (toSym_sumOfTests j j' h x y)

/-- A test `z` of `R ⊗ S` at a point `u` of `R` is `(u + z)_R`. -/
theorem testSeries_evalLeft (z : R ⊗ S ⟶ 𝟙_ (CalculusCfg Sym)) (u : 𝟙_ (CalculusCfg Sym) ⟶ R) :
    testSeries j' (evalLeft z u) =
      execute (Set.range j) (pointSeries j u + testSeries (tensorIn j j' h) z) :=
  congrArg Additive.ofMul (toSym_evalLeft j j' h z u)

/-- A test `z` of `R ⊗ S` at a point `v` of `S` is `(v + z)_S`. -/
theorem testSeries_evalRight (z : R ⊗ S ⟶ 𝟙_ (CalculusCfg Sym)) (v : 𝟙_ (CalculusCfg Sym) ⟶ S) :
    testSeries j (evalRight z v) =
      execute (Set.range j') (pointSeries j' v + testSeries (tensorIn j j' h) z) :=
  congrArg Additive.ofMul (toSym_evalRight j j' h z v)

/-- A point `p` of `R ⊗ S` at a test `x` of `R` is `(x + p)_R`. -/
theorem pointSeries_coevalLeft (p : 𝟙_ (CalculusCfg Sym) ⟶ R ⊗ S) (x : R ⟶ 𝟙_ (CalculusCfg Sym)) :
    pointSeries j' (coevalLeft p x) =
      execute (Set.range j) (testSeries j x + pointSeries (tensorIn j j' h) p) :=
  congrArg Additive.ofMul (toSym_coevalLeft j j' h p x)

/-- A point `p` of `R ⊗ S` at a test `y` of `S` is `(y + p)_S`. -/
theorem pointSeries_coevalRight (p : 𝟙_ (CalculusCfg Sym) ⟶ R ⊗ S)
    (y : S ⟶ 𝟙_ (CalculusCfg Sym)) :
    pointSeries j (coevalRight p y) =
      execute (Set.range j') (testSeries j' y + pointSeries (tensorIn j j' h) p) :=
  congrArg Additive.ofMul (toSym_coevalRight j j' h p y)

end Evaluations

/-! ## The slack tensor and par, read in `Sym` -/

section Connectives

variable {q : Additive (CfgSeries Sym) → Prop} {A B : SlackType (scalarFocus q)}
  {j : A.interface.ports ↪ Sym} {j' : B.interface.ports ↪ Sym} (h : ∀ a b, j a ≠ j' b)
  {t : Sym → Sign} {P Q : Set Sym} {U X V Y : Set (Additive (CfgSeries Sym))}

/-- **The points of the slack tensor, read in `Sym`, are the sums of points**: when, read in
`Sym`, the points of `A` and `B` are the series `U` on `P` and `V` on `Q` with the signs `t`, the
points of `A ⊗s B` are `U + V`. -/
theorem mem_tensor_points_iff (hjt : ∀ a, A.interface.sign a = t (j a))
    (hjt' : ∀ a, B.interface.sign a = t (j' a)) (hP : Set.range j = P) (hQ : Set.range j' = Q)
    (hU : ∀ u, u ∈ A.points ↔ pointSeries j u ∈ U)
    (hV : ∀ v, v ∈ B.points ↔ pointSeries j' v ∈ V)
    (hUl : ∀ σ ∈ U, LiesOn σ t P) (hVl : ∀ σ ∈ V, LiesOn σ t Q)
    (p : 𝟙_ (CalculusCfg Sym) ⟶ A.interface ⊗ B.interface) :
    p ∈ (A.tensor B).points ↔ pointSeries (tensorIn j j' h) p ∈ U + V := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [pointSeries_sumOfPoints]
    exact Set.add_mem_add ((hU u).1 hu) ((hV v).1 hv)
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨u, rfl⟩ := exists_pointSeries hjt (σ := a) (by rw [hP]; exact hUl a ha)
    obtain ⟨v, rfl⟩ := exists_pointSeries hjt' (σ := b) (by rw [hQ]; exact hVl b hb)
    refine ⟨u, (hU u).2 ha, v, (hV v).2 hb, pointSeries_injective (tensorIn j j' h) ?_⟩
    rw [pointSeries_sumOfPoints]
    exact hab

/-- **The tests of the slack tensor, read in `Sym`, are the maps** `C(A, B*)` of Definition 8.13:
the series `z` on `P ∪ Q` with the opposite signs such that `(u + z)_P` is a test of `B` for
each point `u` of `A`, and `(v + z)_Q` a test of `A` for each point `v` of `B`. -/
theorem mem_tensor_tests_iff (hjt : ∀ a, A.interface.sign a = t (j a))
    (hjt' : ∀ a, B.interface.sign a = t (j' a)) (hP : Set.range j = P) (hQ : Set.range j' = Q)
    (hU : ∀ u, u ∈ A.points ↔ pointSeries j u ∈ U) (hX : ∀ x, x ∈ A.tests ↔ testSeries j x ∈ X)
    (hV : ∀ v, v ∈ B.points ↔ pointSeries j' v ∈ V)
    (hY : ∀ y, y ∈ B.tests ↔ testSeries j' y ∈ Y)
    (hUl : ∀ σ ∈ U, LiesOn σ t P) (hVl : ∀ σ ∈ V, LiesOn σ t Q)
    (z : A.interface ⊗ B.interface ⟶ 𝟙_ (CalculusCfg Sym)) :
    z ∈ (A.tensor B).tests ↔
      testSeries (tensorIn j j' h) z ∈ UniformPoints.mapsOn (flipSigns t) P Q U Y V X := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun a ha => ?_, fun b hb => ?_⟩
    · have hl := liesOn_testSeries (tensorIn_sign hjt hjt' h) z
      rwa [range_tensorIn, hP, hQ] at hl
    · obtain ⟨u, rfl⟩ := exists_pointSeries hjt (σ := a) (by rw [hP]; exact hUl a ha)
      have hz := (hY _).1 (h₁ u ((hU u).2 ha))
      rwa [testSeries_evalLeft j j' h, hP] at hz
    · obtain ⟨v, rfl⟩ := exists_pointSeries hjt' (σ := b) (by rw [hQ]; exact hVl b hb)
      have hz := (hX _).1 (h₂ v ((hV v).2 hb))
      rwa [testSeries_evalRight j j' h, hQ] at hz
  · rintro ⟨-, h₁, h₂⟩
    refine ⟨fun u hu => (hY _).2 ?_, fun v hv => (hX _).2 ?_⟩
    · rw [testSeries_evalLeft j j' h, hP]
      exact h₁ _ ((hU u).1 hu)
    · rw [testSeries_evalRight j j' h, hQ]
      exact h₂ _ ((hV v).1 hv)

/-- **The points of the slack par, read in `Sym`, are the maps** `C(A*, B)`: the series `p` on
`P ∪ Q` with the signs `t` such that `(x + p)_P` is a point of `B` for each test `x` of `A`, and
`(y + p)_Q` a point of `A` for each test `y` of `B`. -/
theorem mem_par_points_iff (hjt : ∀ a, A.interface.sign a = t (j a))
    (hjt' : ∀ a, B.interface.sign a = t (j' a)) (hP : Set.range j = P) (hQ : Set.range j' = Q)
    (hU : ∀ u, u ∈ A.points ↔ pointSeries j u ∈ U) (hX : ∀ x, x ∈ A.tests ↔ testSeries j x ∈ X)
    (hV : ∀ v, v ∈ B.points ↔ pointSeries j' v ∈ V)
    (hY : ∀ y, y ∈ B.tests ↔ testSeries j' y ∈ Y)
    (hXl : ∀ σ ∈ X, LiesOn σ (flipSigns t) P) (hYl : ∀ σ ∈ Y, LiesOn σ (flipSigns t) Q)
    (p : 𝟙_ (CalculusCfg Sym) ⟶ A.interface ⊗ B.interface) :
    p ∈ (A.par B).points ↔
      pointSeries (tensorIn j j' h) p ∈ UniformPoints.mapsOn t P Q X V Y U := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun a ha => ?_, fun b hb => ?_⟩
    · have hl := liesOn_pointSeries (tensorIn_sign hjt hjt' h) p
      rwa [range_tensorIn, hP, hQ] at hl
    · obtain ⟨x, rfl⟩ := exists_testSeries hjt (σ := a) (by rw [hP]; exact hXl a ha)
      have hp := (hV _).1 (h₁ x ((hX x).2 ha))
      rwa [pointSeries_coevalLeft j j' h, hP] at hp
    · obtain ⟨y, rfl⟩ := exists_testSeries hjt' (σ := b) (by rw [hQ]; exact hYl b hb)
      have hp := (hU _).1 (h₂ y ((hY y).2 hb))
      rwa [pointSeries_coevalRight j j' h, hQ] at hp
  · rintro ⟨-, h₁, h₂⟩
    refine ⟨fun x hx => (hV _).2 ?_, fun y hy => (hU _).2 ?_⟩
    · rw [pointSeries_coevalLeft j j' h, hP]
      exact h₁ _ ((hX x).1 hx)
    · rw [pointSeries_coevalRight j j' h, hQ]
      exact h₂ _ ((hY y).1 hy)

/-- **The tests of the slack par, read in `Sym`, are the sums of tests** `X + Y`. -/
theorem mem_par_tests_iff (hjt : ∀ a, A.interface.sign a = t (j a))
    (hjt' : ∀ a, B.interface.sign a = t (j' a)) (hP : Set.range j = P) (hQ : Set.range j' = Q)
    (hX : ∀ x, x ∈ A.tests ↔ testSeries j x ∈ X)
    (hY : ∀ y, y ∈ B.tests ↔ testSeries j' y ∈ Y)
    (hXl : ∀ σ ∈ X, LiesOn σ (flipSigns t) P) (hYl : ∀ σ ∈ Y, LiesOn σ (flipSigns t) Q)
    (z : A.interface ⊗ B.interface ⟶ 𝟙_ (CalculusCfg Sym)) :
    z ∈ (A.par B).tests ↔ testSeries (tensorIn j j' h) z ∈ X + Y := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [testSeries_sumOfTests]
    exact Set.add_mem_add ((hX x).1 hx) ((hY y).1 hy)
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨x, rfl⟩ := exists_testSeries hjt (σ := a) (by rw [hP]; exact hXl a ha)
    obtain ⟨y, rfl⟩ := exists_testSeries hjt' (σ := b) (by rw [hQ]; exact hYl b hb)
    refine ⟨x, (hX x).2 ha, y, (hY y).2 hb, testSeries_injective (tensorIn j j' h) ?_⟩
    rw [testSeries_sumOfTests]
    exact hab

end Connectives

/-! ## The types of formulas -/

section Formulas

variable {q : Additive (CfgSeries Sym) → Prop} {s : Sym → Sign} (T : SlackInterpretation q s)

variable (s) in
/-- The interface of a leaf `a`: one port, with the sign `s a`. -/
def leafInterface (a : Sym) : CalculusCfg Sym :=
  ⟨PUnit, fun _ => s a⟩

variable (s) in
/-- The placement of the port of the interface of the leaf `a` at `a`. -/
def leafIn (a : Sym) : (leafInterface s a).ports ↪ Sym :=
  ⟨fun _ => a, fun _ _ _ => rfl⟩

theorem range_leafIn (a : Sym) : Set.range (leafIn s a) = {a} :=
  Set.ext fun _ =>
    ⟨fun ⟨_, hb⟩ => hb.symm, fun hb => ⟨PUnit.unit, (Set.mem_singleton_iff.1 hb).symm⟩⟩

/-- **The slack type of a leaf** over Cfg of the calculus: on one port with the sign `s a`, the
points and the tests that `T` gives the leaf, read in `Sym`. A point meets a test in an outcome
that the focus accepts, as `T` says (`SlackInterpretation.meet_leaf`). -/
noncomputable def leafType (a : Sym) : SlackType (scalarFocus q) where
  interface := leafInterface s a
  points := {u | pointSeries (leafIn s a) u ∈ T.leafPoints a}
  tests := {x | testSeries (leafIn s a) x ∈ T.leafTests a}
  compatible := by
    intro u hu x hx
    show scalarFocus q (u ≫ x)
    rw [scalarFocus_comp_iff q (leafIn s a), range_leafIn]
    exact T.meet_leaf a _ hu _ hx

/-- **The slack type of a formula** over Cfg of the calculus (Paper III at main 556a49f3,
Definition 8.13, LOG-453): at a leaf, the type that `T` gives it; at `G ⊗ H` and at `G ⅋ H`, the
slack tensor `(Ψ ⊗ Φ, U · V, C(A, B*))` and the slack par of `Types/` of the types of the two
sides. -/
noncomputable def formulaType : Formula Sym → SlackType (scalarFocus q)
  | .leaf a => leafType T a
  | .tensor G H => SlackType.tensor (formulaType G) (formulaType H)
  | .par G H => SlackType.par (formulaType G) (formulaType H)

theorem formulaType_leaf (a : Sym) : formulaType T (.leaf a) = leafType T a :=
  rfl

/-- The type of `G ⊗ H` is the tensor of the types of `G` and `H` in the monoidal category of
slack types (`Contraction.Logic.SlackType.monoidalCategory`). -/
theorem formulaType_tensor (G H : Formula Sym) :
    formulaType T (.tensor G H) = formulaType T G ⊗ formulaType T H :=
  rfl

theorem formulaType_par (G H : Formula Sym) :
    formulaType T (.par G H) = SlackType.par (formulaType T G) (formulaType T H) :=
  rfl

/-- Each port of the interface of the type of a formula is at its leaf. -/
def formulaPlace : (F : Formula Sym) → (formulaType T F).interface.ports → Sym
  | .leaf a => fun _ => a
  | .tensor G H => Sum.elim (formulaPlace G) (formulaPlace H)
  | .par G H => Sum.elim (formulaPlace G) (formulaPlace H)

theorem formulaPlace_sign : ∀ (F : Formula Sym) (p : (formulaType T F).interface.ports),
    (formulaType T F).interface.sign p = s (formulaPlace T F p)
  | .leaf _, _ => rfl
  | .tensor G H, p => by
    rcases p with p | p
    exacts [formulaPlace_sign G p, formulaPlace_sign H p]
  | .par G H, p => by
    rcases p with p | p
    exacts [formulaPlace_sign G p, formulaPlace_sign H p]

variable [DecidableEq Sym]

theorem formulaPlace_mem : ∀ (F : Formula Sym) (p : (formulaType T F).interface.ports),
    formulaPlace T F p ∈ F.leaves
  | .leaf _, _ => Finset.mem_singleton_self _
  | .tensor G H, p => by
    rcases p with p | p
    exacts [Finset.mem_union_left _ (formulaPlace_mem G p),
      Finset.mem_union_right _ (formulaPlace_mem H p)]
  | .par G H, p => by
    rcases p with p | p
    exacts [Finset.mem_union_left _ (formulaPlace_mem G p),
      Finset.mem_union_right _ (formulaPlace_mem H p)]

theorem range_formulaPlace : ∀ F : Formula Sym, Set.range (formulaPlace T F) = ↑F.leaves
  | .leaf a => by
    rw [Formula.leaves, Finset.coe_singleton]
    exact range_leafIn (s := s) a
  | .tensor G H => by
    show Set.range (Sum.elim (formulaPlace T G) (formulaPlace T H)) = ↑(G.leaves ∪ H.leaves)
    rw [Set.Sum.elim_range, range_formulaPlace G, range_formulaPlace H, Finset.coe_union]
  | .par G H => by
    show Set.range (Sum.elim (formulaPlace T G) (formulaPlace T H)) = ↑(G.leaves ∪ H.leaves)
    rw [Set.Sum.elim_range, range_formulaPlace G, range_formulaPlace H, Finset.coe_union]

theorem formulaPlace_ne {G H : Formula Sym} (hd : Disjoint G.leaves H.leaves)
    (p : (formulaType T G).interface.ports) (p' : (formulaType T H).interface.ports) :
    formulaPlace T G p ≠ formulaPlace T H p' :=
  fun h => Finset.disjoint_left.1 hd (formulaPlace_mem T G p) (h ▸ formulaPlace_mem T H p')

theorem formulaPlace_injective :
    ∀ F : Formula Sym, F.DistinctLeaves → Function.Injective (formulaPlace T F)
  | .leaf _, _ => fun _ _ _ => rfl
  | .tensor G H, ⟨hG, hH, hd⟩ =>
    (formulaPlace_injective G hG).sumElim (formulaPlace_injective H hH) (formulaPlace_ne T hd)
  | .par G H, ⟨hG, hH, hd⟩ =>
    (formulaPlace_injective G hG).sumElim (formulaPlace_injective H hH) (formulaPlace_ne T hd)

/-- **The placement of the type of a formula with distinct leaves**: each port at its leaf. -/
def formulaPlacement (F : Formula Sym) (hF : F.DistinctLeaves) :
    (formulaType T F).interface.ports ↪ Sym :=
  ⟨formulaPlace T F, formulaPlace_injective T F hF⟩

theorem formulaPlacement_sign (F : Formula Sym) (hF : F.DistinctLeaves)
    (p : (formulaType T F).interface.ports) :
    (formulaType T F).interface.sign p = s (formulaPlacement T F hF p) :=
  formulaPlace_sign T F p

theorem range_formulaPlacement (F : Formula Sym) (hF : F.DistinctLeaves) :
    Set.range (formulaPlacement T F hF) = ↑F.leaves :=
  range_formulaPlace T F

/-- **The slack types of formulas over Cfg, read in `Sym`, are those of one set of symbols**
(Paper III at main 556a49f3, Definition 8.13, LOG-453): for a formula with distinct leaves, a
morphism is a point of its type over Cfg exactly when, read in `Sym` at the leaves, it is a
point of the formula in `T`, and a test exactly when it is a test of the formula. At `G ⊗ H` and
at `G ⅋ H` these are `mem_tensor_points_iff`, `mem_tensor_tests_iff`, `mem_par_points_iff` and
`mem_par_tests_iff`. -/
theorem mem_formulaType_iff : ∀ {F : Formula Sym} (hF : F.DistinctLeaves),
    (∀ u, u ∈ (formulaType T F).points ↔
      pointSeries (formulaPlacement T F hF) u ∈ T.points F) ∧
      ∀ x, x ∈ (formulaType T F).tests ↔ testSeries (formulaPlacement T F hF) x ∈ T.tests F
  | .leaf _, _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | .tensor G H, ⟨hG, hH, hd⟩ => by
    obtain ⟨hU, hX⟩ := mem_formulaType_iff hG
    obtain ⟨hV, hY⟩ := mem_formulaType_iff hH
    have hp := mem_tensor_points_iff (A := formulaType T G) (B := formulaType T H)
      (j := formulaPlacement T G hG) (j' := formulaPlacement T H hH) (t := s)
      (formulaPlace_ne T hd) (formulaPlacement_sign T G hG) (formulaPlacement_sign T H hH)
      (range_formulaPlacement T G hG) (range_formulaPlacement T H hH) hU hV
      (fun _ => T.liesOn_of_mem_points) (fun _ => T.liesOn_of_mem_points)
    have ht := mem_tensor_tests_iff (A := formulaType T G) (B := formulaType T H)
      (j := formulaPlacement T G hG) (j' := formulaPlacement T H hH) (t := s)
      (formulaPlace_ne T hd) (formulaPlacement_sign T G hG) (formulaPlacement_sign T H hH)
      (range_formulaPlacement T G hG) (range_formulaPlacement T H hH) hU hX hV hY
      (fun _ => T.liesOn_of_mem_points) (fun _ => T.liesOn_of_mem_points)
    exact ⟨hp, ht⟩
  | .par G H, ⟨hG, hH, hd⟩ => by
    obtain ⟨hU, hX⟩ := mem_formulaType_iff hG
    obtain ⟨hV, hY⟩ := mem_formulaType_iff hH
    have hp := mem_par_points_iff (A := formulaType T G) (B := formulaType T H)
      (j := formulaPlacement T G hG) (j' := formulaPlacement T H hH) (t := s)
      (formulaPlace_ne T hd) (formulaPlacement_sign T G hG) (formulaPlacement_sign T H hH)
      (range_formulaPlacement T G hG) (range_formulaPlacement T H hH) hU hX hV hY
      (fun _ => T.liesOn_of_mem_tests) (fun _ => T.liesOn_of_mem_tests)
    have ht := mem_par_tests_iff (A := formulaType T G) (B := formulaType T H)
      (j := formulaPlacement T G hG) (j' := formulaPlacement T H hH) (t := s)
      (formulaPlace_ne T hd) (formulaPlacement_sign T G hG) (formulaPlacement_sign T H hH)
      (range_formulaPlacement T G hG) (range_formulaPlacement T H hH) hX hY
      (fun _ => T.liesOn_of_mem_tests) (fun _ => T.liesOn_of_mem_tests)
    exact ⟨hp, ht⟩

/-- **The points of the type of a formula over Cfg, read in `Sym`, are its points in `T`**. -/
theorem image_formulaType_points {F : Formula Sym} (hF : F.DistinctLeaves) :
    pointSeries (formulaPlacement T F hF) '' (formulaType T F).points = T.points F := by
  ext σ
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ((mem_formulaType_iff T hF).1 u).1 hu
  · intro hσ
    obtain ⟨u, rfl⟩ := exists_pointSeries (formulaPlacement_sign T F hF) (σ := σ)
      (by rw [range_formulaPlacement]; exact T.liesOn_of_mem_points hσ)
    exact ⟨u, ((mem_formulaType_iff T hF).1 u).2 hσ, rfl⟩

/-- **The tests of the type of a formula over Cfg, read in `Sym`, are its tests in `T`**. -/
theorem image_formulaType_tests {F : Formula Sym} (hF : F.DistinctLeaves) :
    testSeries (formulaPlacement T F hF) '' (formulaType T F).tests = T.tests F := by
  ext σ
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((mem_formulaType_iff T hF).2 x).1 hx
  · intro hσ
    obtain ⟨x, rfl⟩ := exists_testSeries (formulaPlacement_sign T F hF) (σ := σ)
      (by rw [range_formulaPlacement]; exact T.liesOn_of_mem_tests hσ)
    exact ⟨x, ((mem_formulaType_iff T hF).2 x).2 hσ, rfl⟩

/-- **The types of formulas are slack, from Cfg** (Paper III at main 556a49f3, Proposition
8.15(1), LOG-455, the types): `SlackInterpretation.meet` again, from the compatibility of the
slack types of `Types/` over Cfg of the calculus. -/
theorem meet_of_formulaType {F : Formula Sym} (hF : F.DistinctLeaves)
    {u x : Additive (CfgSeries Sym)} (hu : u ∈ T.points F) (hx : x ∈ T.tests F) :
    q (execute ↑F.leaves (u + x)) := by
  rw [← image_formulaType_points T hF] at hu
  rw [← image_formulaType_tests T hF] at hx
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨x, hx, rfl⟩ := hx
  have h := (scalarFocus_comp_iff q (formulaPlacement T F hF) u x).1
    ((formulaType T F).compatible hu hx)
  rwa [range_formulaPlacement] at h

end Formulas

end CalculusCfg

end Contraction.AtOne
