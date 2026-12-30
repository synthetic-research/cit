import TranscendentalSyntaxMathlib.Types.Closing
import TranscendentalSyntaxMathlib.Types.Intervals
import TranscendentalSyntaxMathlib.Types.Tensor

/-!
# The par of types

Paper III (Logic) at 964c2c6a, for a focus on the scalars, the morphisms `I ⟶ I` of the unit
object of a monoidal category: Definition 4.9 (tensors, LOG-036) for the slack and the
interval par, `A ⅋s B := (A* ⊗s B*)*` and `A ⅋ B := (A* ⊗ B*)*`, defined directly on `R ⊗ S`, so
that no dual object is needed; Proposition 4.10 (LOG-037), item 4, the par on maps; Theorem 4.11
(interval formulas, LOG-038), item 1 for the par, and from item 3 the par on maps;
Corollary 4.12 (LOG-039), item 2 for the par; and Proposition 4.13 (the ends of a tensor,
LOG-040), item 1 for the par. Also, at main 34894def, Proposition 3.11(3) (LOG-019; Proposition
3.6(3) at 964c2c6a) for the par of closed predicates.

* `coevalLeft p x` and `coevalRight p y`: the points `x ∘ p` of `S` and `y ∘ p` of `R` given by
  a point `p` of `R ⊗ S` and tests `x` of `R` and `y` of `S`; staging: `comp_sumOfTests`,
  `comp_sumOfTests'`.
* Proposition 3.11(3) for the par: it preserves all meets of closed predicates in each argument,
  the empty meet included (`Focus.par_iInter_left`, `Focus.par_iInter_right`), by
  `Focus.polar_iInter` and the stability on the tests,
  `Focus.testPolar_testSums_testClosure_left` and `Focus.testPolar_testSums_testClosure_right`,
  with the staging `Focus.mem_testPolar_testSums` and `Focus.mem_testPolar_testSums'`; and it is
  monotone (`Focus.par_mono`).
* `SlackType.par A B := (R ⊗ S, C(A*, B), X + Y)`: its points `p` send the tests of `A` to
  points of `B` and the tests of `B` to points of `A`, and its tests are the sums `x + y`;
  `SlackType.intervalPar A B := clt(A ⅋s B)`; on maps, `SlackType.IsMap.par` and
  `SlackType.IsMap.intervalPar` (Proposition 4.10(4) and Theorem 4.11(3): the par acts as
  `f ⊗ g`), with `coevalLeft_tensorHom`, `coevalRight_tensorHom` and `sumOfTests_tensorHom`.
* Theorem 4.11(1): `SlackType.parPoints_eq`, `SlackType.isInterval_intervalPar`,
  `SlackType.testPolar_intervalPar_tests` and `SlackType.intervalPar_eq_ival`
  (`A ⅋ B = ⟨(U ⅋ V') ∧ (U' ⅋ V), U' ⅋ V'⟩`); for tight types
  `SlackType.intervalPar_eq_ival_of_isTight` and `SlackType.isTight_intervalPar`.
* Proposition 4.13(1) for the par: `SlackType.up_intervalPar` (`up(A ⅋ B) = up A ⅋ up B`)
  and `SlackType.isMap_low_intervalPar` (the identity is a map
  `low A ⅋ low B ⟶ low(A ⅋ B)`); and `low` and `up` fix the units:
  `SlackType.low_intervalUnit`, `SlackType.up_intervalUnit`,
  `SlackType.low_parUnit`, `SlackType.up_parUnit`.
* Corollary 4.12(2) for the par: `SlackType.par_allPoints` (`G(R) ⅋s B = G(R ⊗ S)`) and
  `SlackType.intervalPar_closedAllPoints` (`G'(R) ⅋ B = G'(R ⊗ S)` for `B` with closed
  points).

It uses `Contraction.Logic.Focus` with its polars and closures (`TranscendentalSyntaxMathlib.Types.Polars`), the
types `SlackType.allPoints` and `SlackType.closedAllPoints` of
`TranscendentalSyntaxMathlib.Types.Types`, `SlackType.closeTestsObj` (`TranscendentalSyntaxMathlib.Types.Closing`),
`SlackType.ival` and its lemmas (`TranscendentalSyntaxMathlib.Types.Intervals`), the sums of tests, the par
of closed predicates and the units of `TranscendentalSyntaxMathlib.Types.Tensor`, and no declaration of the core.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R S : C}

/-- The point `x ∘ p` of `S` given by a point `p` of `R ⊗ S` and a test `x` of `R`. -/
def coevalLeft (p : 𝟙_ C ⟶ R ⊗ S) (x : R ⟶ 𝟙_ C) : 𝟙_ C ⟶ S :=
  p ≫ x ▷ S ≫ (λ_ S).hom

/-- The point `y ∘ p` of `R` given by a point `p` of `R ⊗ S` and a test `y` of `S`. -/
def coevalRight (p : 𝟙_ C ⟶ R ⊗ S) (y : S ⟶ 𝟙_ C) : 𝟙_ C ⟶ R :=
  p ≫ R ◁ y ≫ (ρ_ R).hom

/-- Staging: the outcome of `p` against `x + y` is that of `x ∘ p` against `y`. -/
theorem comp_sumOfTests (p : 𝟙_ C ⟶ R ⊗ S) (x : R ⟶ 𝟙_ C) (y : S ⟶ 𝟙_ C) :
    p ≫ sumOfTests x y = coevalLeft p x ≫ y := by
  unfold sumOfTests coevalLeft
  rw [tensorHom_def]
  simp only [Category.assoc, leftUnitor_naturality]

/-- Staging: the outcome of `p` against `x + y` is that of `y ∘ p` against `x`. -/
theorem comp_sumOfTests' (p : 𝟙_ C ⟶ R ⊗ S) (x : R ⟶ 𝟙_ C) (y : S ⟶ 𝟙_ C) :
    p ≫ sumOfTests x y = coevalRight p y ≫ x := by
  unfold sumOfTests coevalRight
  rw [tensorHom_def', unitors_equal]
  simp only [Category.assoc, rightUnitor_naturality]

theorem coevalLeft_tensorHom {R' S' : C} (p : 𝟙_ C ⟶ R ⊗ S) (f : R ⟶ R') (g : S ⟶ S')
    (x : R' ⟶ 𝟙_ C) : coevalLeft (p ≫ (f ⊗ₘ g)) x = coevalLeft p (f ≫ x) ≫ g := by
  unfold coevalLeft
  rw [tensorHom_def, comp_whiskerRight]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]

theorem coevalRight_tensorHom {R' S' : C} (p : 𝟙_ C ⟶ R ⊗ S) (f : R ⟶ R') (g : S ⟶ S')
    (y : S' ⟶ 𝟙_ C) : coevalRight (p ≫ (f ⊗ₘ g)) y = coevalRight p (g ≫ y) ≫ f := by
  unfold coevalRight
  rw [tensorHom_def', whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

theorem sumOfTests_tensorHom {R' S' : C} (f : R ⟶ R') (g : S ⟶ S') (x : R' ⟶ 𝟙_ C)
    (y : S' ⟶ 𝟙_ C) : (f ⊗ₘ g) ≫ sumOfTests x y = sumOfTests (f ≫ x) (g ≫ y) := by
  simp only [sumOfTests, tensorHom_comp_tensorHom_assoc]

theorem Focus.par_mono (q : Focus (𝟙_ C) (𝟙_ C)) {U U' : Set (𝟙_ C ⟶ R)}
    {V V' : Set (𝟙_ C ⟶ S)} (hU : U ⊆ U') (hV : V ⊆ V') : q.par U V ⊆ q.par U' V' :=
  q.testPolar_anti (image2_subset (q.polar_anti hU) (q.polar_anti hV))

/-- Staging for the par: a point `p` of `R ⊗ S` passes every sum of `X + Y` exactly when, for
every test `y` of `Y`, the point `y ∘ p` of `R` passes every test of `X`. -/
theorem Focus.mem_testPolar_testSums (q : Focus (𝟙_ C) (𝟙_ C)) {X : Set (R ⟶ 𝟙_ C)}
    {Y : Set (S ⟶ 𝟙_ C)} {p : 𝟙_ C ⟶ R ⊗ S} :
    p ∈ q.testPolar (testSums X Y) ↔ ∀ y ∈ Y, coevalRight p y ∈ q.testPolar X := by
  simp only [Focus.mem_testPolar, testSums, forall_mem_image2, comp_sumOfTests']
  exact ⟨fun h y hy x hx => h x hx y hy, fun h x hx y hy => h y hy x hx⟩

/-- Staging for the par: a point `p` of `R ⊗ S` passes every sum of `X + Y` exactly when, for
every test `x` of `X`, the point `x ∘ p` of `S` passes every test of `Y`. -/
theorem Focus.mem_testPolar_testSums' (q : Focus (𝟙_ C) (𝟙_ C)) {X : Set (R ⟶ 𝟙_ C)}
    {Y : Set (S ⟶ 𝟙_ C)} {p : 𝟙_ C ⟶ R ⊗ S} :
    p ∈ q.testPolar (testSums X Y) ↔ ∀ x ∈ X, coevalLeft p x ∈ q.testPolar Y := by
  simp only [Focus.mem_testPolar, testSums, forall_mem_image2, comp_sumOfTests]

/-- Stability on the tests: `pol(cl(X) + Y) = pol(X + Y)`. -/
theorem Focus.testPolar_testSums_testClosure_left (q : Focus (𝟙_ C) (𝟙_ C))
    (X : Set (R ⟶ 𝟙_ C)) (Y : Set (S ⟶ 𝟙_ C)) :
    q.testPolar (testSums (q.testClosure X) Y) = q.testPolar (testSums X Y) := by
  ext p
  rw [Focus.mem_testPolar_testSums, Focus.mem_testPolar_testSums, Focus.testPolar_testClosure]

/-- Stability on the tests: `pol(X + cl(Y)) = pol(X + Y)`. -/
theorem Focus.testPolar_testSums_testClosure_right (q : Focus (𝟙_ C) (𝟙_ C))
    (X : Set (R ⟶ 𝟙_ C)) (Y : Set (S ⟶ 𝟙_ C)) :
    q.testPolar (testSums X (q.testClosure Y)) = q.testPolar (testSums X Y) := by
  ext p
  rw [Focus.mem_testPolar_testSums', Focus.mem_testPolar_testSums', Focus.testPolar_testClosure]

/-- **Proposition 3.11(3)** (Paper III at main 34894def, LOG-019): the par preserves all meets
in its first argument, the empty meet included: `(⋀ᵢ Uᵢ) ⅋ V = ⋀ᵢ (Uᵢ ⅋ V)` for closed `Uᵢ`,
with the meet the pointwise "and" (`Focus.extent_iInf`). By `pol(⋀ᵢ Uᵢ) = cl(pol(Uᵢ) for some
i)` (`Focus.polar_iInter`) and stability on the tests. -/
theorem Focus.par_iInter_left (q : Focus (𝟙_ C) (𝟙_ C)) {ι : Sort*} {U : ι → Set (𝟙_ C ⟶ R)}
    (hU : ∀ i, q.IsClosed (U i)) (V : Set (𝟙_ C ⟶ S)) :
    q.par (⋂ i, U i) V = ⋂ i, q.par (U i) V := by
  rw [Focus.par, q.polar_iInter hU, Focus.testPolar_testSums_testClosure_left, testSums,
    image2_iUnion_left, Focus.testPolar_iUnion]
  rfl

/-- **Proposition 3.11(3)**: the par preserves all meets in its second argument, the empty meet
included: `U ⅋ (⋀ᵢ Vᵢ) = ⋀ᵢ (U ⅋ Vᵢ)` for closed `Vᵢ`. -/
theorem Focus.par_iInter_right (q : Focus (𝟙_ C) (𝟙_ C)) {ι : Sort*} (U : Set (𝟙_ C ⟶ R))
    {V : ι → Set (𝟙_ C ⟶ S)} (hV : ∀ i, q.IsClosed (V i)) :
    q.par U (⋂ i, V i) = ⋂ i, q.par U (V i) := by
  rw [Focus.par, q.polar_iInter hV, Focus.testPolar_testSums_testClosure_right, testSums,
    image2_iUnion_right, Focus.testPolar_iUnion]
  rfl

namespace SlackType

variable {q : Focus (𝟙_ C) (𝟙_ C)}

/-- The points of `A ⅋s B`, Paper III's `C(A*, B)` on `R ⊗ S`: the points `p` of `R ⊗ S` with
`V(x ∘ p)` for every test `x` of `A` and `U(y ∘ p)` for every test `y` of `B`. -/
def parPoints (A B : SlackType q) : Set (𝟙_ C ⟶ A.interface ⊗ B.interface) :=
  {p | (∀ x ∈ A.tests, coevalLeft p x ∈ B.points) ∧ (∀ y ∈ B.tests, coevalRight p y ∈ A.points)}

/-- The slack par `A ⅋s B := (A* ⊗s B*)* = (R ⊗ S, C(A*, B), X + Y)` (Paper III at 964c2c6a,
Definition 4.9, LOG-036), defined directly on `R ⊗ S`. -/
def par (A B : SlackType q) : SlackType q :=
  ⟨A.interface ⊗ B.interface, parPoints A B, testSums A.tests B.tests, by
    rintro p hp _ ⟨x, hx, y, hy, rfl⟩
    change q (p ≫ sumOfTests x y)
    rw [comp_sumOfTests]
    exact B.compatible (hp.1 x hx) hy⟩

@[simp] theorem par_interface (A B : SlackType q) :
    (par A B).interface = A.interface ⊗ B.interface := rfl

@[simp] theorem par_points (A B : SlackType q) : (par A B).points = parPoints A B := rfl

@[simp] theorem par_tests (A B : SlackType q) :
    (par A B).tests = testSums A.tests B.tests := rfl

/-- The interval par `A ⅋ B := (A* ⊗ B*)* = clt(A ⅋s B)` (Definition 4.9). -/
def intervalPar (A B : SlackType q) : SlackType q :=
  closeTestsObj q (par A B)

/-- **Proposition 4.10(4)** for the par (Paper III at 964c2c6a, LOG-037): on maps `f : A ⟶ A'` and
`g : B ⟶ B'`, the par acts as `f ⊗ g`. -/
theorem IsMap.par {A A' B B' : SlackType q} {f : A.interface ⟶ A'.interface}
    {g : B.interface ⟶ B'.interface} (hf : IsMap A A' f) (hg : IsMap B B' g) :
    IsMap (par A B) (par A' B') (f ⊗ₘ g) := by
  refine ⟨?_, ?_⟩
  · intro (p : 𝟙_ C ⟶ A.interface ⊗ B.interface) hp
    change p ≫ (f ⊗ₘ g) ∈ parPoints A' B'
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rw [coevalLeft_tensorHom]
      exact hg.1 (hp.1 _ (hf.2 hx))
    · rw [coevalRight_tensorHom]
      exact hf.1 (hp.2 _ (hg.2 hy))
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    change (f ⊗ₘ g) ≫ sumOfTests x y ∈ testSums A.tests B.tests
    rw [sumOfTests_tensorHom]
    exact mem_image2_of_mem (hf.2 hx) (hg.2 hy)

/-- The interval par acts on maps as `f ⊗ g` (Theorem 4.11(3), on maps). -/
theorem IsMap.intervalPar {A A' B B' : SlackType q} {f : A.interface ⟶ A'.interface}
    {g : B.interface ⟶ B'.interface} (hf : IsMap A A' f) (hg : IsMap B B' g) :
    IsMap (intervalPar A B) (intervalPar A' B') (f ⊗ₘ g) :=
  (hf.par hg).closeTestsObj

/-! ### Theorem 4.11(1) for the par -/

/-- **Theorem 4.11(1)** for the par: when `U` and `V` are closed, the points of `A ⅋s B` are
`pol(X + pol(V)) ∧ pol(pol(U) + Y)`, a closed predicate. -/
theorem parPoints_eq {A B : SlackType q} (hU : q.IsClosed A.points)
    (hV : q.IsClosed B.points) :
    parPoints A B = q.testPolar (testSums A.tests (q.polar B.points)) ∩
      q.testPolar (testSums (q.polar A.points) B.tests) := by
  ext p
  have e1 : ∀ x, coevalLeft p x ∈ B.points ↔ ∀ y ∈ q.polar B.points, q (p ≫ sumOfTests x y) := by
    intro x
    conv_lhs => rw [← hV]
    simp only [Focus.closure_eq_testPolar, Focus.mem_testPolar, comp_sumOfTests]
  have e2 : ∀ y, coevalRight p y ∈ A.points ↔ ∀ x ∈ q.polar A.points, q (p ≫ sumOfTests x y) := by
    intro y
    conv_lhs => rw [← hU]
    simp only [Focus.closure_eq_testPolar, Focus.mem_testPolar, comp_sumOfTests']
  simp only [parPoints, mem_inter_iff, mem_ofPred_eq, Focus.mem_testPolar, testSums,
    forall_mem_image2, e1, e2]
  exact and_congr Iff.rfl ⟨fun h x hx y hy => h y hy x hx, fun h y hy x hx => h x hx y hy⟩

/-- **Theorem 4.11(1)**: `A ⅋ B` is an interval type when `A` and `B` have closed points. -/
theorem isInterval_intervalPar {A B : SlackType q} (hU : q.IsClosed A.points)
    (hV : q.IsClosed B.points) : IsInterval q (intervalPar A B) := by
  refine ⟨?_, q.isTestClosed_testClosure _⟩
  change q.IsClosed (parPoints A B)
  rw [parPoints_eq hU hV]
  exact Focus.IsClosed.inter q (q.isClosed_testPolar _) (q.isClosed_testPolar _)

/-- **Theorem 4.11(1)**: the upper end of `A ⅋ B` is `U' ⅋ V'`. -/
theorem testPolar_intervalPar_tests {A B : SlackType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) :
    q.testPolar (intervalPar A B).tests = q.par (q.testPolar A.tests) (q.testPolar B.tests) := by
  change q.testPolar (q.testClosure (testSums A.tests B.tests)) =
    q.testPolar (testSums (q.polar (q.testPolar A.tests)) (q.polar (q.testPolar B.tests)))
  rw [Focus.testPolar_testClosure, ← Focus.testClosure_eq_polar, ← Focus.testClosure_eq_polar, hX,
    hY]

/-- **Theorem 4.11(1)** for the par (Paper III at 964c2c6a, LOG-038):
`A ⅋ B = ⟨(U ⅋ V') ∧ (U' ⅋ V), U' ⅋ V'⟩` for interval types `A = ⟨U, U'⟩` and `B = ⟨V, V'⟩`, where
`U' = pol(X)` and `V' = pol(Y)`. -/
theorem intervalPar_eq_ival {A B : SlackType q} (hA : IsInterval q A) (hB : IsInterval q B) :
    intervalPar A B =
      ival q (q.par A.points (q.testPolar B.tests) ∩ q.par (q.testPolar A.tests) B.points)
        (q.par (q.testPolar A.tests) (q.testPolar B.tests))
        (inter_subset_left.trans (q.par_mono A.compatible subset_rfl)) := by
  have hX : q.polar (q.testPolar A.tests) = A.tests := hA.2
  have hY : q.polar (q.testPolar B.tests) = B.tests := hB.2
  change (⟨_, parPoints A B, q.testClosure (testSums A.tests B.tests), _⟩ : SlackType q) =
    ⟨_, _, q.polar (q.par (q.testPolar A.tests) (q.testPolar B.tests)), _⟩
  congr 1
  · rw [parPoints_eq hA.1 hB.1]
    simp only [Focus.par, hX, hY]
    exact inter_comm _ _
  · simp only [Focus.par, hX, hY]
    rfl

/-- **Theorem 4.11(1)** with `U = U'` and `V = V'`: the par of tight types is `⟨U ⅋ V, U ⅋ V⟩`. -/
theorem intervalPar_eq_ival_of_isTight {A B : SlackType q} (hA : IsTight q A)
    (hB : IsTight q B) :
    intervalPar A B = ival q (q.par A.points B.points) (q.par A.points B.points) subset_rfl := by
  rw [intervalPar_eq_ival (isTight_le_isInterval A hA) (isTight_le_isInterval B hB)]
  refine ival_congr ?_ ?_
  · rw [← hA.1, ← hB.1, inter_self]
  · rw [← hA.1, ← hB.1]

/-- **Theorem 4.11(3)** for the par: the par of tight types is tight. -/
theorem isTight_intervalPar {A B : SlackType q} (hA : IsTight q A) (hB : IsTight q B) :
    IsTight q (intervalPar A B) := by
  rw [intervalPar_eq_ival_of_isTight hA hB]
  exact isTight_ival_self (q.isClosed_testPolar _)

/-! ### Proposition 4.13(1) for the par -/

/-- **Proposition 4.13(1)** (Paper III at 964c2c6a, LOG-040): `up(A ⅋ B) = up A ⅋ up B`; both are
`⟨U' ⅋ V', U' ⅋ V'⟩`. -/
theorem up_intervalPar {A B : SlackType q} (hA : IsInterval q A) (hB : IsInterval q B) :
    ival q (q.testPolar (intervalPar A B).tests) (q.testPolar (intervalPar A B).tests) subset_rfl =
      intervalPar (ival q (q.testPolar A.tests) (q.testPolar A.tests) subset_rfl)
        (ival q (q.testPolar B.tests) (q.testPolar B.tests) subset_rfl) := by
  rw [intervalPar_eq_ival_of_isTight (isTight_ival_self (q.isClosed_testPolar _))
    (isTight_ival_self (q.isClosed_testPolar _))]
  refine ival_congr ?_ ?_
  · exact testPolar_intervalPar_tests hA.2 hB.2
  · rw [testPolar_intervalPar_tests hA.2 hB.2]
    rfl

/-- **Proposition 4.13(1)**: the identity is a map `low A ⅋ low B ⟶ low(A ⅋ B)`, so `low` is lax
for the par. -/
theorem isMap_low_intervalPar {A B : SlackType q} (hA : IsInterval q A)
    (hB : IsInterval q B) :
    IsMap (intervalPar (ival q A.points A.points subset_rfl) (ival q B.points B.points subset_rfl))
      (ival q (intervalPar A B).points (intervalPar A B).points subset_rfl)
      (𝟙 (A.interface ⊗ B.interface)) := by
  refine (isMap_iff_of_isTight
    (isTight_intervalPar (isTight_ival_self hA.1) (isTight_ival_self hB.1))
    (isTight_ival_self (isInterval_intervalPar hA.1 hB.1).1) _).2
    fun (p : 𝟙_ C ⟶ A.interface ⊗ B.interface) hp => ?_
  change p ≫ 𝟙 _ ∈ parPoints A B
  rw [Category.comp_id]
  exact ⟨fun x hx => hp.1 x (A.tests_subset_polar hx),
    fun y hy => hp.2 y (B.tests_subset_polar hy)⟩

variable (q) in
/-- **Proposition 4.13(1)**: `low` and `up` fix the unit `1` of the tensor, which is tight. -/
theorem low_intervalUnit :
    ival q (intervalUnit q).points (intervalUnit q).points subset_rfl = intervalUnit q :=
  (isTight_intervalUnit (q := q)).ival_eq

variable (q) in
theorem up_intervalUnit :
    ival q (q.testPolar (intervalUnit q).tests) (q.testPolar (intervalUnit q).tests) subset_rfl =
      intervalUnit q :=
  (isTight_intervalUnit (q := q)).up_eq

variable (q) in
/-- **Proposition 4.13(1)**: `low` and `up` fix the unit `⊥` of the par, which is tight. -/
theorem low_parUnit : ival q (parUnit q).points (parUnit q).points subset_rfl = parUnit q :=
  (isTight_parUnit (q := q)).ival_eq

variable (q) in
theorem up_parUnit :
    ival q (q.testPolar (parUnit q).tests) (q.testPolar (parUnit q).tests) subset_rfl =
      parUnit q :=
  (isTight_parUnit (q := q)).up_eq

/-! ### Corollary 4.12(2) for the par -/

/-- **Corollary 4.12(2)** for the par (Paper III at 964c2c6a, LOG-039): `G(R) ⅋s B = G(R ⊗ S)`. -/
theorem par_allPoints (R : C) (B : SlackType q) :
    par (allPoints q R) B = allPoints q (R ⊗ B.interface) := by
  change (⟨R ⊗ B.interface, parPoints (allPoints q R) B, testSums ∅ B.tests, _⟩ :
    SlackType q) = ⟨R ⊗ B.interface, univ, ∅, _⟩
  congr 1
  · exact eq_univ_of_forall fun p => ⟨fun x hx => hx.elim, fun _ _ => mem_univ _⟩
  · exact image2_empty_left

/-- **Corollary 4.12(2)** for the par: `G'(R) ⅋ B = G'(R ⊗ S)` when `B` has closed points. -/
theorem intervalPar_closedAllPoints (R : C) {B : SlackType q} (hV : q.IsClosed B.points) :
    intervalPar (closedAllPoints q R) B = closedAllPoints q (R ⊗ B.interface) := by
  have hx : ∀ (p : 𝟙_ C ⟶ R ⊗ B.interface) (x : R ⟶ 𝟙_ C) (y : B.interface ⟶ 𝟙_ C),
      x ∈ q.testClosure (∅ : Set (R ⟶ 𝟙_ C)) → q (p ≫ sumOfTests x y) := by
    intro p x y hx
    rw [comp_sumOfTests']
    have h0 : coevalRight p y ∈ q.testPolar (∅ : Set (R ⟶ 𝟙_ C)) := fun _ h => h.elim
    exact hx h0
  change (⟨R ⊗ B.interface, parPoints (closedAllPoints q R) B,
    q.testClosure (testSums (q.testClosure ∅) B.tests), _⟩ : SlackType q) =
    ⟨R ⊗ B.interface, univ, q.testClosure ∅, _⟩
  congr 1
  · refine eq_univ_of_forall fun p => ⟨fun x hx' => ?_, fun _ _ => mem_univ _⟩
    rw [← hV]
    intro y _
    change q (coevalLeft p x ≫ y)
    rw [← comp_sumOfTests]
    exact hx p x y hx'
  · apply Subset.antisymm
    · refine (q.testClosure_subset_iff (q.isTestClosed_testClosure _)).2 ?_
      rintro _ ⟨x, hx', y, -, rfl⟩
      intro p _
      exact hx p x y hx'
    · exact q.testClosure_mono (empty_subset _)

end SlackType

end Contraction.Logic
