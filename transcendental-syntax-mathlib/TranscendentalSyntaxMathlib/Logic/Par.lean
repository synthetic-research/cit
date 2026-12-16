import TranscendentalSyntaxMathlib.Logic.Closing
import TranscendentalSyntaxMathlib.Logic.Intervals
import TranscendentalSyntaxMathlib.Logic.Tensor

/-!
# The par of types

Paper III (Logic) at 964c2c6a, for a focus on the scalars, the morphisms `I ⟶ I` of the unit
object of a monoidal category: Definition 4.9 (tensors, LOG-036) for the compatible and the
interval par, `A ⅋c B := (A* ⊗c B*)*` and `A ⅋ B := (A* ⊗ B*)*`, defined directly on `R ⊗ S`, so
that no dual object is needed; Proposition 4.10 (LOG-037), item 4, the par on maps; Theorem 4.11
(interval formulas, LOG-038), item 1 for the par, and from item 3 the par on maps;
Corollary 4.12 (LOG-039), item 2 for the par; and Proposition 4.13 (the ends of a tensor,
LOG-040), item 1 for the par.

* `coevalLeft p x` and `coevalRight p y`: the points `x ∘ p` of `S` and `y ∘ p` of `R` given by
  a point `p` of `R ⊗ S` and tests `x` of `R` and `y` of `S`; staging: `comp_sumOfTests`,
  `comp_sumOfTests'`.
* `CompatibleType.par A B := (R ⊗ S, C(A*, B), X + Y)`: its points `p` send the tests of `A` to
  points of `B` and the tests of `B` to points of `A`, and its tests are the sums `x + y`;
  `CompatibleType.intervalPar A B := clt(A ⅋c B)`; on maps, `CompatibleType.IsMap.par` and
  `CompatibleType.IsMap.intervalPar` (Proposition 4.10(4) and Theorem 4.11(3): the par acts as
  `f ⊗ g`), with `coevalLeft_tensorHom`, `coevalRight_tensorHom` and `sumOfTests_tensorHom`.
* Theorem 4.11(1): `CompatibleType.parPoints_eq`, `CompatibleType.isInterval_intervalPar`,
  `CompatibleType.testPolar_intervalPar_tests` and `CompatibleType.intervalPar_eq_ival`
  (`A ⅋ B = ⟨(U ⅋ V') ∧ (U' ⅋ V), U' ⅋ V'⟩`); for tight types
  `CompatibleType.intervalPar_eq_ival_of_isTight` and `CompatibleType.isTight_intervalPar`.
* Proposition 4.13(1) for the par: `CompatibleType.up_intervalPar` (`up(A ⅋ B) = up A ⅋ up B`)
  and `CompatibleType.isMap_low_intervalPar` (the identity is a map
  `low A ⅋ low B ⟶ low(A ⅋ B)`); and `low` and `up` fix the units:
  `CompatibleType.low_intervalUnit`, `CompatibleType.up_intervalUnit`,
  `CompatibleType.low_parUnit`, `CompatibleType.up_parUnit`.
* Corollary 4.12(2) for the par: `CompatibleType.par_allPoints` (`G(R) ⅋c B = G(R ⊗ S)`) and
  `CompatibleType.intervalPar_closedAllPoints` (`G'(R) ⅋ B = G'(R ⊗ S)` for `B` with closed
  points).

It uses `Contraction.Logic.Focus` with its polars and closures (`TranscendentalSyntaxMathlib.Logic.Polars`), the
types `CompatibleType.allPoints` and `CompatibleType.closedAllPoints` of
`TranscendentalSyntaxMathlib.Logic.Types`, `CompatibleType.closeTestsObj` (`TranscendentalSyntaxMathlib.Logic.Closing`),
`CompatibleType.ival` and its lemmas (`TranscendentalSyntaxMathlib.Logic.Intervals`), the sums of tests, the par
of closed predicates and the units of `TranscendentalSyntaxMathlib.Logic.Tensor`, and no declaration of the core.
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

namespace CompatibleType

variable {q : Focus (𝟙_ C) (𝟙_ C)}

/-- The points of `A ⅋c B`, Paper III's `C(A*, B)` on `R ⊗ S`: the points `p` of `R ⊗ S` with
`V(x ∘ p)` for every test `x` of `A` and `U(y ∘ p)` for every test `y` of `B`. -/
def parPoints (A B : CompatibleType q) : Set (𝟙_ C ⟶ A.interface ⊗ B.interface) :=
  {p | (∀ x ∈ A.tests, coevalLeft p x ∈ B.points) ∧ (∀ y ∈ B.tests, coevalRight p y ∈ A.points)}

/-- The compatible par `A ⅋c B := (A* ⊗c B*)* = (R ⊗ S, C(A*, B), X + Y)` (Paper III at 964c2c6a,
Definition 4.9, LOG-036), defined directly on `R ⊗ S`. -/
def par (A B : CompatibleType q) : CompatibleType q :=
  ⟨A.interface ⊗ B.interface, parPoints A B, testSums A.tests B.tests, by
    rintro p hp _ ⟨x, hx, y, hy, rfl⟩
    change q (p ≫ sumOfTests x y)
    rw [comp_sumOfTests]
    exact B.compatible (hp.1 x hx) hy⟩

@[simp] theorem par_interface (A B : CompatibleType q) :
    (par A B).interface = A.interface ⊗ B.interface := rfl

@[simp] theorem par_points (A B : CompatibleType q) : (par A B).points = parPoints A B := rfl

@[simp] theorem par_tests (A B : CompatibleType q) :
    (par A B).tests = testSums A.tests B.tests := rfl

/-- The interval par `A ⅋ B := (A* ⊗ B*)* = clt(A ⅋c B)` (Definition 4.9). -/
def intervalPar (A B : CompatibleType q) : CompatibleType q :=
  closeTestsObj q (par A B)

/-- **Proposition 4.10(4)** for the par (Paper III at 964c2c6a, LOG-037): on maps `f : A ⟶ A'` and
`g : B ⟶ B'`, the par acts as `f ⊗ g`. -/
theorem IsMap.par {A A' B B' : CompatibleType q} {f : A.interface ⟶ A'.interface}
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
theorem IsMap.intervalPar {A A' B B' : CompatibleType q} {f : A.interface ⟶ A'.interface}
    {g : B.interface ⟶ B'.interface} (hf : IsMap A A' f) (hg : IsMap B B' g) :
    IsMap (intervalPar A B) (intervalPar A' B') (f ⊗ₘ g) :=
  (hf.par hg).closeTestsObj

/-! ### Theorem 4.11(1) for the par -/

/-- **Theorem 4.11(1)** for the par: when `U` and `V` are closed, the points of `A ⅋c B` are
`pol(X + pol(V)) ∧ pol(pol(U) + Y)`, a closed predicate. -/
theorem parPoints_eq {A B : CompatibleType q} (hU : q.IsClosed A.points)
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
theorem isInterval_intervalPar {A B : CompatibleType q} (hU : q.IsClosed A.points)
    (hV : q.IsClosed B.points) : IsInterval q (intervalPar A B) := by
  refine ⟨?_, q.isTestClosed_testClosure _⟩
  change q.IsClosed (parPoints A B)
  rw [parPoints_eq hU hV]
  exact Focus.IsClosed.inter q (q.isClosed_testPolar _) (q.isClosed_testPolar _)

/-- **Theorem 4.11(1)**: the upper end of `A ⅋ B` is `U' ⅋ V'`. -/
theorem testPolar_intervalPar_tests {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) :
    q.testPolar (intervalPar A B).tests = q.par (q.testPolar A.tests) (q.testPolar B.tests) := by
  change q.testPolar (q.testClosure (testSums A.tests B.tests)) =
    q.testPolar (testSums (q.polar (q.testPolar A.tests)) (q.polar (q.testPolar B.tests)))
  rw [Focus.testPolar_testClosure, ← Focus.testClosure_eq_polar, ← Focus.testClosure_eq_polar, hX,
    hY]

/-- **Theorem 4.11(1)** for the par (Paper III at 964c2c6a, LOG-038):
`A ⅋ B = ⟨(U ⅋ V') ∧ (U' ⅋ V), U' ⅋ V'⟩` for interval types `A = ⟨U, U'⟩` and `B = ⟨V, V'⟩`, where
`U' = pol(X)` and `V' = pol(Y)`. -/
theorem intervalPar_eq_ival {A B : CompatibleType q} (hA : IsInterval q A) (hB : IsInterval q B) :
    intervalPar A B =
      ival q (q.par A.points (q.testPolar B.tests) ∩ q.par (q.testPolar A.tests) B.points)
        (q.par (q.testPolar A.tests) (q.testPolar B.tests))
        (inter_subset_left.trans (q.par_mono A.compatible subset_rfl)) := by
  have hX : q.polar (q.testPolar A.tests) = A.tests := hA.2
  have hY : q.polar (q.testPolar B.tests) = B.tests := hB.2
  change (⟨_, parPoints A B, q.testClosure (testSums A.tests B.tests), _⟩ : CompatibleType q) =
    ⟨_, _, q.polar (q.par (q.testPolar A.tests) (q.testPolar B.tests)), _⟩
  congr 1
  · rw [parPoints_eq hA.1 hB.1]
    simp only [Focus.par, hX, hY]
    exact inter_comm _ _
  · simp only [Focus.par, hX, hY]
    rfl

/-- **Theorem 4.11(1)** with `U = U'` and `V = V'`: the par of tight types is `⟨U ⅋ V, U ⅋ V⟩`. -/
theorem intervalPar_eq_ival_of_isTight {A B : CompatibleType q} (hA : IsTight q A)
    (hB : IsTight q B) :
    intervalPar A B = ival q (q.par A.points B.points) (q.par A.points B.points) subset_rfl := by
  rw [intervalPar_eq_ival (isTight_le_isInterval A hA) (isTight_le_isInterval B hB)]
  refine ival_congr ?_ ?_
  · rw [← hA.1, ← hB.1, inter_self]
  · rw [← hA.1, ← hB.1]

/-- **Theorem 4.11(3)** for the par: the par of tight types is tight. -/
theorem isTight_intervalPar {A B : CompatibleType q} (hA : IsTight q A) (hB : IsTight q B) :
    IsTight q (intervalPar A B) := by
  rw [intervalPar_eq_ival_of_isTight hA hB]
  exact isTight_ival_self (q.isClosed_testPolar _)

/-! ### Proposition 4.13(1) for the par -/

/-- **Proposition 4.13(1)** (Paper III at 964c2c6a, LOG-040): `up(A ⅋ B) = up A ⅋ up B`; both are
`⟨U' ⅋ V', U' ⅋ V'⟩`. -/
theorem up_intervalPar {A B : CompatibleType q} (hA : IsInterval q A) (hB : IsInterval q B) :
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
theorem isMap_low_intervalPar {A B : CompatibleType q} (hA : IsInterval q A)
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

/-- **Corollary 4.12(2)** for the par (Paper III at 964c2c6a, LOG-039): `G(R) ⅋c B = G(R ⊗ S)`. -/
theorem par_allPoints (R : C) (B : CompatibleType q) :
    par (allPoints q R) B = allPoints q (R ⊗ B.interface) := by
  change (⟨R ⊗ B.interface, parPoints (allPoints q R) B, testSums ∅ B.tests, _⟩ :
    CompatibleType q) = ⟨R ⊗ B.interface, univ, ∅, _⟩
  congr 1
  · exact eq_univ_of_forall fun p => ⟨fun x hx => hx.elim, fun _ _ => mem_univ _⟩
  · exact image2_empty_left

/-- **Corollary 4.12(2)** for the par: `G'(R) ⅋ B = G'(R ⊗ S)` when `B` has closed points. -/
theorem intervalPar_closedAllPoints (R : C) {B : CompatibleType q} (hV : q.IsClosed B.points) :
    intervalPar (closedAllPoints q R) B = closedAllPoints q (R ⊗ B.interface) := by
  have hx : ∀ (p : 𝟙_ C ⟶ R ⊗ B.interface) (x : R ⟶ 𝟙_ C) (y : B.interface ⟶ 𝟙_ C),
      x ∈ q.testClosure (∅ : Set (R ⟶ 𝟙_ C)) → q (p ≫ sumOfTests x y) := by
    intro p x y hx
    rw [comp_sumOfTests']
    have h0 : coevalRight p y ∈ q.testPolar (∅ : Set (R ⟶ 𝟙_ C)) := fun _ h => h.elim
    exact hx h0
  change (⟨R ⊗ B.interface, parPoints (closedAllPoints q R) B,
    q.testClosure (testSums (q.testClosure ∅) B.tests), _⟩ : CompatibleType q) =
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

end CompatibleType

end Contraction.Logic
