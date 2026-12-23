import TranscendentalSyntaxMathlib.Connections.FiveFoci
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.OneSetModel
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Records
import TranscendentalSyntaxMathlib.UniformPoints.Readings

/-!
# Shift systems and the third class at the foci of Theorem 5.84(3)

Paper III (Logic) at main c907da17, Theorem 5.84 (LOG-194, every formula), part (3), on the series
at 1 in one set of symbols (`OneSetModel.lean`): hypotheses (H1) and (H5) of the abstract theorem
behind it (`UniformPoints/Readings.lean`), at the foci of the theorem. These are the foci of the
three cases of Lemma 5.83 (LOG-196, shapes); the words are those of Section 5.5, the paragraph
"Directions", for a configuration `E_0` without literals and the multiples `j E_0`, the series
with the weight `j` at `E_0` and `0` elsewhere (`Series.single E₀ j`).

* **(H1) in cases (1) and (3)** (`isShiftSet_multiples`, `exists_shiftSystem_of_stacksOn`): a
  shift set along `E_0`, a nonempty set `Θ` of numbers with `Θ + Θ ⊆ Θ` such that the focus
  accepts `j E_0` for every `j ∈ Θ`, gives a shift set of scalars, the `j E_0`
  (`UniformPoints.IsShiftSet`). If the focus stacks on it, the scalars that it tolerates and the
  gain `0` form a unital shift system (`UniformPoints.ShiftSystem.ofStacksOn`). Case (1) is the
  case `E_0 = [ ]` with a gapped shift set; that it is gapped is not used here.
* **(H1) in case (2)** (`AddsAlong`, `Isolates`, `shiftSystemOfAddsAlong`): if the focus isolates
  `E_0` and adds along `E_0` with the gain `κ > 0` from the level `σ_0`, the multiples `t E_0`
  for `t ∈ T := S' + κ`, where `S'` holds the numbers of `S_F(E_0)` that are at least `σ_0`, and
  the gain `κ E_0` form a shift system, as in the appendix proof of Lemma 5.83, case (2): a
  scalar of `K_L` is a multiple `m E_0` with `m + T ⊆ S_F(E_0)` (`acceptedWith_addsAlong`), and
  these multiples satisfy `M' + M' + κ ⊆ M'`. That the focus accepts only scalars with finite
  weights, and the condition on intervals, are not used here.
* **(H5) and the third class** (`weightsFocus`, `absorbs_iff_mem_absorbed`,
  `absorbsOnlyZero_iff`, `thirdClass_iff`): reading a focus on the weights of the scalars at the
  configurations without literals, as Proposition 3.17 (LOG-025) is read in
  `Connections/FiveFoci.lean`, a scalar is absorbed in the sense of `UniformPoints.Absorbs`
  exactly when its weights are absorbed (Definition 3.12, LOG-020), so (H5), no scalar absorbed
  but `0`, says that the focus is not absorbing. At a focus that accepts multiples of `E_0` of
  unbounded weight the focus accepts a scalar and is not bounded (Definition 3.16, LOG-024), so
  it lies in the third class of Proposition 3.17 exactly when (H5) holds. Every focus of
  Theorem 5.84(3) is such a focus: one that stacks on a shift set along `E_0` that holds a
  positive number (`exists_le_of_shiftSet`; the numbers of a gapped shift set are at least `1`),
  and one that adds along `E_0` with a gain from some level (`AddsAlong.exists_le`).
* **Theorem 5.84(3), second clause, from (H2) to (H4)** (`uniformPoints_eq_of_stacksOn`,
  `uniformPoints_eq_of_addsAlong`): so, at these foci in the third class, the uniform points of
  a formula with distinct leaves are exactly the series of its proof nets, for any class of
  interpretations with the snake property for which (H2), (H3) and (H4) hold
  (`UniformPoints.uniformPoints_eq`).

Package declarations used: `Weights.IsBounded` (from `Connections/FiveFoci.lean`);
`MonoidFocus`, `MonoidFocus.absorbed`, `MonoidFocus.IsAbsorbing` (from `Types/Scalars.lean`);
`LiteralFree` (from `Lists/AtOne/Logic/Records.lean`); `isScalar_iff` (from `OneSetModel.lean`);
`Series.single`, `Series.IsScalar` (from `Lists/AtOne/Scalars.lean` and `Lists/AtOne/Series.lean`);
`UniformPoints.IsScalar`, `UniformPoints.isScalar_zero`, `UniformPoints.IsScalar.add` (from
`UniformPoints/Execution.lean`); `UniformPoints.acceptedWith`, `UniformPoints.ShiftSystem`,
`UniformPoints.IsShiftSet`, `UniformPoints.StacksOn`, `UniformPoints.ShiftSystem.ofStacksOn` (from
`UniformPoints/Shifts.lean`); `UniformPoints.Interpretation`, `UniformPoints.uniformPoints`,
`UniformPoints.linkSeries` (from `UniformPoints/Formulas.lean`); `UniformPoints.Absorbs`,
`UniformPoints.HasShapes`, `UniformPoints.HasTraps`, `UniformPoints.HasRegisters`,
`UniformPoints.uniformPoints_eq` (from `UniformPoints/Readings.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open Contraction.Logic
open UniformPoints (IsScalar ShiftSystem IsShiftSet StacksOn acceptedWith Absorbs)
open scoped ENNReal

universe u

variable {Sym : Type u} [DecidableEq Sym]

/-! ## Multiples of a configuration -/

/-- A multiple `j E_0` of a configuration without literals is a scalar. -/
theorem isScalar_single {E₀ : Configuration Sym} (hE₀ : E₀.Free Set.univ) (j : ℝ≥0∞) :
    IsScalar (Series.single E₀ j) := by
  refine isScalar_iff.2 fun E hE => ?_
  by_cases h : E = E₀
  · exact h ▸ hE₀
  · exact absurd (by simp [Series.single, h]) hE

omit [DecidableEq Sym] in
theorem single_add_single (E₀ : Configuration Sym) (j j' : ℝ≥0∞) :
    Series.single E₀ j + Series.single E₀ j' = Series.single E₀ (j + j') := by
  funext E
  by_cases h : E = E₀ <;> simp [Series.single, h]

omit [DecidableEq Sym] in
theorem single_apply_self (E₀ : Configuration Sym) (j : ℝ≥0∞) : Series.single E₀ j E₀ = j := by
  simp [Series.single]

/-- The multiples `j E_0` for `j ∈ Θ`. -/
noncomputable def multiples (E₀ : Configuration Sym) (Θ : Set ℝ≥0∞) : Set (Series Sym) :=
  Series.single E₀ '' Θ

/-! ## (H1) in cases (1) and (3): shift sets -/

/-- **A shift set along `E_0`** (Paper III at main c907da17, Section 5.5, the paragraph
"Directions"), a nonempty set `Θ` of numbers with `Θ + Θ ⊆ Θ` such that the focus accepts `j E_0`
for every `j ∈ Θ`, is a shift set of scalars, the multiples `j E_0`. The scalars that it
tolerates are `acceptedWith q (multiples E₀ Θ)`. -/
theorem isShiftSet_multiples {q : Series Sym → Prop} {E₀ : Configuration Sym}
    (hE₀ : E₀.Free Set.univ) {Θ : Set ℝ≥0∞} (hne : Θ.Nonempty)
    (hadd : ∀ j ∈ Θ, ∀ j' ∈ Θ, j + j' ∈ Θ) (hq : ∀ j ∈ Θ, q (Series.single E₀ j)) :
    IsShiftSet q (multiples E₀ Θ) where
  nonempty := hne.image _
  isScalar := by
    rintro _ ⟨j, -, rfl⟩
    exact isScalar_single hE₀ j
  add_mem := by
    rintro _ ⟨j, hj, rfl⟩ _ ⟨j', hj', rfl⟩
    exact ⟨j + j', hadd j hj j' hj', (single_add_single E₀ j j').symm⟩
  accepts := by
    rintro _ ⟨j, hj, rfl⟩
    exact hq j hj

/-- **(H1) at the foci of cases (1) and (3) of Lemma 5.83** (LOG-196), read in the targets of
Theorem 5.84 (LOG-194): a focus that stacks on a shift set along `E_0` has a unital shift system,
whose tolerated scalars are those that the shift set tolerates. -/
theorem exists_shiftSystem_of_stacksOn {q : Series Sym → Prop} {E₀ : Configuration Sym}
    (hE₀ : E₀.Free Set.univ) {Θ : Set ℝ≥0∞} (hne : Θ.Nonempty)
    (hadd : ∀ j ∈ Θ, ∀ j' ∈ Θ, j + j' ∈ Θ) (hq : ∀ j ∈ Θ, q (Series.single E₀ j))
    (hstack : StacksOn q (multiples E₀ Θ)) :
    ∃ S : ShiftSystem q, S.tolerated = acceptedWith q (multiples E₀ Θ) ∧ S.Unital :=
  ⟨ShiftSystem.ofStacksOn (isShiftSet_multiples hE₀ hne hadd hq) hstack, rfl, rfl⟩

/-! ## (H1) in case (2): a gain from a level -/

/-- `S_F(E_0)`: the numbers `λ` with `q(λ E_0)` (Paper III at main c907da17, Section 5.5, the
paragraph "Directions"). -/
def acceptedMultiples (q : Series Sym → Prop) (E₀ : Configuration Sym) : Set ℝ≥0∞ :=
  {j | q (Series.single E₀ j)}

/-- The focus **isolates** `E_0` when every scalar that it accepts with a positive weight on `E_0`
is a multiple of `E_0` (Section 5.5, the paragraph "Directions"). -/
def Isolates (q : Series Sym → Prop) (E₀ : Configuration Sym) : Prop :=
  ∀ c, IsScalar c → q c → c E₀ ≠ 0 → ∃ μ, c = Series.single E₀ μ

/-- The focus **adds along `E_0` with the gain `κ > 0` from the level `σ_0`** when `S_F(E_0)` has
a number at least `σ_0` and `s + s' + κ ∈ S_F(E_0)` for all numbers `s, s' ≥ σ_0` of `S_F(E_0)`
(Section 5.5, the paragraph "Directions"). -/
def AddsAlong (q : Series Sym → Prop) (E₀ : Configuration Sym) (κ σ₀ : ℝ≥0∞) : Prop :=
  0 < κ ∧ (∃ s ∈ acceptedMultiples q E₀, σ₀ ≤ s) ∧
    ∀ s ∈ acceptedMultiples q E₀, ∀ s' ∈ acceptedMultiples q E₀, σ₀ ≤ s → σ₀ ≤ s' →
      s + s' + κ ∈ acceptedMultiples q E₀

/-- The shifts `T = S' + κ` of case (2): the numbers `s + κ` for `s ∈ S_F(E_0)` with `s ≥ σ_0`. -/
def gainShifts (q : Series Sym → Prop) (E₀ : Configuration Sym) (κ σ₀ : ℝ≥0∞) : Set ℝ≥0∞ :=
  {t | ∃ s ∈ acceptedMultiples q E₀, σ₀ ≤ s ∧ t = s + κ}

/-- **The scalars of `K_L` in case (2)** (the appendix proof of Lemma 5.83 (LOG-196), case (2)):
if the focus isolates `E_0` and adds along it with a gain from a level, a scalar accepted with
every `t E_0`, `t ∈ T`, added is a multiple `m E_0` with `m + T ⊆ S_F(E_0)`. -/
theorem acceptedWith_addsAlong {q : Series Sym → Prop} {E₀ : Configuration Sym}
    (hE₀ : E₀.Free Set.univ) (hiso : Isolates q E₀) {κ σ₀ : ℝ≥0∞} (hadd : AddsAlong q E₀ κ σ₀)
    {c : Series Sym} (hc : c ∈ acceptedWith q (multiples E₀ (gainShifts q E₀ κ σ₀))) :
    c = Series.single E₀ (c E₀) ∧
      ∀ t ∈ gainShifts q E₀ κ σ₀, c E₀ + t ∈ acceptedMultiples q E₀ := by
  obtain ⟨hκ, ⟨s₀, hs₀, hσs₀⟩, -⟩ := hadd
  have hT : s₀ + κ ∈ gainShifts q E₀ κ σ₀ := ⟨s₀, hs₀, hσs₀, rfl⟩
  have hq₁ := hc.2 _ ⟨_, hT, rfl⟩
  have hpos : (c + Series.single E₀ (s₀ + κ)) E₀ ≠ 0 := by
    rw [Pi.add_apply, single_apply_self]
    exact (lt_of_lt_of_le hκ (le_add_self.trans le_add_self)).ne'
  obtain ⟨μ, hμ⟩ := hiso _ (hc.1.add (isScalar_single hE₀ _)) hq₁ hpos
  have hc_eq : c = Series.single E₀ (c E₀) := by
    funext E
    by_cases h : E = E₀
    · rw [h, single_apply_self]
    · have hE := congrFun hμ E
      simp only [Pi.add_apply, Series.single, h, ite_false, add_zero] at hE
      simp [Series.single, h, hE]
  refine ⟨hc_eq, fun t ht => ?_⟩
  have h := hc.2 _ ⟨t, ht, rfl⟩
  rw [hc_eq, single_add_single] at h
  exact h

/-- **(H1) at the foci of case (2) of Lemma 5.83** (LOG-196), read in the targets of Theorem 5.84
(LOG-194): if the focus isolates `E_0` and adds along `E_0` with the gain `κ` from the level
`σ_0`, the multiples `t E_0` for `t ∈ T` and the gain `κ E_0` form a shift system. -/
noncomputable def shiftSystemOfAddsAlong {q : Series Sym → Prop} {E₀ : Configuration Sym}
    (hE₀ : E₀.Free Set.univ) (hiso : Isolates q E₀) {κ σ₀ : ℝ≥0∞} (hadd : AddsAlong q E₀ κ σ₀) :
    ShiftSystem q where
  tolerated := multiples E₀ (gainShifts q E₀ κ σ₀)
  gain := Series.single E₀ κ
  nonempty := by
    obtain ⟨-, ⟨s₀, hs₀, hσs₀⟩, -⟩ := hadd
    exact ⟨_, ⟨s₀ + κ, ⟨s₀, hs₀, hσs₀, rfl⟩, rfl⟩⟩
  isScalar_tolerated := by
    rintro _ ⟨t, -, rfl⟩
    exact isScalar_single hE₀ t
  isScalar_gain := isScalar_single hE₀ κ
  add_add_mem c hc c' hc' := by
    refine ⟨(hc.1.add hc'.1).add (isScalar_single hE₀ κ), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hceq, hcT⟩ := acceptedWith_addsAlong hE₀ hiso hadd hc
    obtain ⟨hc'eq, hc'T⟩ := acceptedWith_addsAlong hE₀ hiso hadd hc'
    obtain ⟨s, hs, hσs, rfl⟩ := ht
    have h' := hc'T _ ⟨s, hs, hσs, rfl⟩
    have hT : c' E₀ + (s + κ) + κ ∈ gainShifts q E₀ κ σ₀ :=
      ⟨_, h', hσs.trans (le_add_left le_self_add), rfl⟩
    have h := hcT _ hT
    rw [hceq, hc'eq, single_add_single, single_add_single, single_add_single,
      show c E₀ + c' E₀ + κ + (s + κ) = c E₀ + (c' E₀ + (s + κ) + κ) by ring]
    exact h

/-! ## (H5) and the third class -/

/-- The weights of a series at the configurations without literals. -/
def weightsOf (σ : Series Sym) : LiteralFree Sym → ℝ≥0∞ :=
  fun E => σ E.1

/-- The scalar with the given weights at the configurations without literals. -/
noncomputable def ofWeights (w : LiteralFree Sym → ℝ≥0∞) : Series Sym := by
  classical exact fun E => if h : E.Free Set.univ then w ⟨E, h⟩ else 0

theorem isScalar_ofWeights (w : LiteralFree Sym → ℝ≥0∞) : IsScalar (ofWeights w) := by
  refine isScalar_iff.2 fun E hE => ?_
  by_contra h
  exact hE (by simp [ofWeights, h])

omit [DecidableEq Sym] in
theorem weightsOf_ofWeights (w : LiteralFree Sym → ℝ≥0∞) : weightsOf (ofWeights w) = w := by
  funext E
  simp [weightsOf, ofWeights, E.2]

theorem ofWeights_weightsOf {σ : Series Sym} (h : IsScalar σ) : ofWeights (weightsOf σ) = σ := by
  funext E
  by_cases hE : E.Free Set.univ
  · simp [ofWeights, weightsOf, hE]
  · have h0 : σ E = 0 := by
      by_contra h0
      exact hE (isScalar_iff.1 h E h0)
    simp [ofWeights, hE, h0]

omit [DecidableEq Sym] in
theorem ofWeights_add (w w' : LiteralFree Sym → ℝ≥0∞) :
    ofWeights (w + w') = ofWeights w + ofWeights w' := by
  funext E
  by_cases hE : E.Free Set.univ <;> simp [ofWeights, hE]

/-- **A focus read on the weights of the scalars** at the configurations without literals, the
reading of Proposition 3.17 (LOG-025) in `Connections/FiveFoci.lean`. -/
def weightsFocus (q : Series Sym → Prop) : MonoidFocus (LiteralFree Sym → ℝ≥0∞) :=
  fun w => q (ofWeights w)

/-- A scalar is absorbed, in the sense of `UniformPoints.Absorbs`, exactly when its weights are
absorbed by the focus read on the weights (Definition 3.12, LOG-020). -/
theorem absorbs_iff_mem_absorbed {q : Series Sym → Prop} {c : Series Sym} (hc : IsScalar c) :
    Absorbs q c ↔ weightsOf c ∈ (weightsFocus q).absorbed := by
  constructor
  · intro h s hs
    change q (ofWeights (s + weightsOf c))
    rw [ofWeights_add, ofWeights_weightsOf hc]
    exact h _ (isScalar_ofWeights s) hs
  · intro h σ hσ hqσ
    have hs : weightsFocus q (weightsOf σ) := by
      change q (ofWeights (weightsOf σ))
      rwa [ofWeights_weightsOf hσ]
    have h' := h _ hs
    change q (ofWeights (weightsOf σ + weightsOf c)) at h'
    rwa [ofWeights_add, ofWeights_weightsOf hσ, ofWeights_weightsOf hc] at h'

/-- **(H5) says that the focus is not absorbing** (Definition 3.12, LOG-020, read on the
weights): it absorbs no scalar but `0` exactly when it absorbs no weights but `0`. -/
theorem absorbsOnlyZero_iff {q : Series Sym → Prop} :
    (∀ c, IsScalar c → Absorbs q c → c = 0) ↔ ¬(weightsFocus q).IsAbsorbing := by
  constructor
  · rintro h ⟨w, hw, hw0⟩
    have hc := isScalar_ofWeights w
    have h0 := h _ hc ((absorbs_iff_mem_absorbed hc).2 (by rwa [weightsOf_ofWeights]))
    exact hw0 (by rw [← weightsOf_ofWeights w, h0]; rfl)
  · intro h c hc habs
    have hw : weightsOf c = 0 := by
      by_contra hw
      exact h ⟨_, (absorbs_iff_mem_absorbed hc).1 habs, hw⟩
    rw [← ofWeights_weightsOf hc, hw]
    funext E
    by_cases hE : E.Free Set.univ <;> simp [ofWeights, hE]

omit [DecidableEq Sym] in
/-- A focus that accepts multiples of `E_0` of unbounded weight is not bounded (Definition 3.16,
LOG-024, read on the weights). -/
theorem not_isBounded_weightsFocus {q : Series Sym → Prop} {E₀ : Configuration Sym}
    (hE₀ : E₀.Free Set.univ) (h : ∀ n : ℕ, ∃ j, (n : ℝ≥0∞) ≤ j ∧ q (Series.single E₀ j)) :
    ¬Weights.IsBounded (weightsFocus q) := by
  classical
  intro hb
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hb ⟨E₀, hE₀⟩).ne
  obtain ⟨j, hj, hqj⟩ := h n
  have hacc : weightsFocus q (weightsOf (Series.single E₀ j)) := by
    change q (ofWeights (weightsOf (Series.single E₀ j)))
    rwa [ofWeights_weightsOf (isScalar_single hE₀ j)]
  have hle : (n : ℝ≥0∞) ≤ ⨆ (t) (_ : weightsFocus q t), t ⟨E₀, hE₀⟩ :=
    hj.trans (le_iSup₂_of_le (weightsOf (Series.single E₀ j)) hacc
      (by simp [weightsOf, single_apply_self]))
  exact absurd hn (not_lt.2 hle)

/-- **The third class at the foci of Theorem 5.84(3)** (Proposition 3.17, LOG-025, read on the
weights): at a focus that accepts multiples of `E_0` of unbounded weight, the focus lies in the
third class, accepting some scalar and neither bounded nor absorbing, exactly when (H5) holds. -/
theorem thirdClass_iff {q : Series Sym → Prop} {E₀ : Configuration Sym} (hE₀ : E₀.Free Set.univ)
    (h : ∀ n : ℕ, ∃ j, (n : ℝ≥0∞) ≤ j ∧ q (Series.single E₀ j)) :
    ((∃ t, weightsFocus q t) ∧ ¬Weights.IsBounded (weightsFocus q) ∧
        ¬(weightsFocus q).IsAbsorbing) ↔
      ∀ c, IsScalar c → Absorbs q c → c = 0 := by
  rw [absorbsOnlyZero_iff]
  refine ⟨fun h3 => h3.2.2, fun habs => ⟨?_, not_isBounded_weightsFocus hE₀ h, habs⟩⟩
  obtain ⟨j, -, hqj⟩ := h 0
  refine ⟨weightsOf (Series.single E₀ j), ?_⟩
  change q (ofWeights (weightsOf (Series.single E₀ j)))
  rwa [ofWeights_weightsOf (isScalar_single hE₀ j)]

omit [DecidableEq Sym] in
/-- A focus that accepts the multiples along a shift set that holds a positive number accepts
multiples of unbounded weight. The numbers of a gapped shift set are at least `1`. -/
theorem exists_le_of_shiftSet {q : Series Sym → Prop} {E₀ : Configuration Sym} {Θ : Set ℝ≥0∞}
    (hadd : ∀ j ∈ Θ, ∀ j' ∈ Θ, j + j' ∈ Θ) (hq : ∀ j ∈ Θ, q (Series.single E₀ j))
    {j₀ : ℝ≥0∞} (hj₀ : j₀ ∈ Θ) (hpos : 0 < j₀) :
    ∀ n : ℕ, ∃ j, (n : ℝ≥0∞) ≤ j ∧ q (Series.single E₀ j) := by
  have hmul : ∀ m : ℕ, 1 ≤ m → (m : ℝ≥0∞) * j₀ ∈ Θ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using hj₀
    | succ m _ ih =>
      have h := hadd _ ih _ hj₀
      rwa [show ((m + 1 : ℕ) : ℝ≥0∞) * j₀ = m * j₀ + j₀ by push_cast; ring]
  intro n
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt hpos.ne' (ENNReal.natCast_ne_top n)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm
    · exact h
  exact ⟨_, hm.le, hq _ (hmul m hm1)⟩

omit [DecidableEq Sym] in
/-- A focus that adds along `E_0` with a gain from a level accepts multiples of `E_0` of unbounded
weight. -/
theorem AddsAlong.exists_le {q : Series Sym → Prop} {E₀ : Configuration Sym} {κ σ₀ : ℝ≥0∞}
    (hadd : AddsAlong q E₀ κ σ₀) : ∀ n : ℕ, ∃ j, (n : ℝ≥0∞) ≤ j ∧ q (Series.single E₀ j) := by
  obtain ⟨hκ, ⟨s₀, hs₀, hσs₀⟩, hstep⟩ := hadd
  have hk : ∀ k : ℕ, ∃ s ∈ acceptedMultiples q E₀, σ₀ ≤ s ∧ (k : ℝ≥0∞) * κ ≤ s := by
    intro k
    induction k with
    | zero => exact ⟨s₀, hs₀, hσs₀, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs, hσs, hks⟩ := ih
      refine ⟨s + s + κ, hstep s hs s hs hσs hσs, hσs.trans (le_add_right le_self_add), ?_⟩
      calc ((k + 1 : ℕ) : ℝ≥0∞) * κ = k * κ + κ := by push_cast; ring
        _ ≤ s + κ := add_le_add hks le_rfl
        _ ≤ s + s + κ := add_le_add le_self_add le_rfl
  intro n
  obtain ⟨k, hk'⟩ := ENNReal.exists_nat_mul_gt hκ.ne' (ENNReal.natCast_ne_top n)
  obtain ⟨s, hs, -, hks⟩ := hk k
  exact ⟨s, hk'.le.trans hks, hs⟩

/-! ## Theorem 5.84(3), second clause, from (H2) to (H4) -/

section Readings

variable {s : Sym → Sign} {atom : Sym → Sym} {q : Series Sym → Prop}

/-- **Theorem 5.84(3), second clause, at a focus that stacks on a shift set along `E_0` that holds
a positive number** (cases (1) and (3) of Lemma 5.83), from (H2) to (H4): if the focus lies in
the third class, the uniform points of a formula with distinct leaves are exactly the series of
its proof nets, for any class of interpretations with the snake property for which the shape,
trap and register hypotheses hold, the trap hypothesis for the shift system of the shift set. -/
theorem uniformPoints_eq_of_stacksOn {E₀ : Configuration Sym} (hE₀ : E₀.Free Set.univ)
    {Θ : Set ℝ≥0∞} (hne : Θ.Nonempty) (hadd : ∀ j ∈ Θ, ∀ j' ∈ Θ, j + j' ∈ Θ)
    (hq : ∀ j ∈ Θ, q (Series.single E₀ j)) (hstack : StacksOn q (multiples E₀ Θ)) {j₀ : ℝ≥0∞}
    (hj₀ : j₀ ∈ Θ) (hpos : 0 < j₀)
    (hthird : (∃ t, weightsFocus q t) ∧ ¬Weights.IsBounded (weightsFocus q) ∧
      ¬(weightsFocus q).IsAbsorbing)
    {I : Set (UniformPoints.Interpretation q s)} (hI : ∀ T ∈ I, T.Snake atom)
    {G : Formula Sym} (hG : G.DistinctLeaves) {M₀ : Set (Series Sym)}
    (hM₀ : ∀ r ∈ M₀, IsScalar r) (hshape : UniformPoints.HasShapes atom I G M₀)
    (htrap : UniformPoints.HasTraps atom
      (ShiftSystem.ofStacksOn (isShiftSet_multiples hE₀ hne hadd hq) hstack) I G M₀)
    {Γ : ℕ → Set (Series Sym)} (hreg : UniformPoints.HasRegisters atom I G Γ)
    (hΓs : ∀ m, ∀ g ∈ Γ m, IsScalar g) (hΓ₀ : (0 : Series Sym) ∈ Γ 0)
    (hΓ₂ : ∀ m, 0 < m → ∃ g ∈ Γ m, ∃ g' ∈ Γ m, g ≠ g') :
    UniformPoints.uniformPoints I G =
      {u | ∃ L, IsProofNet atom s G L ∧ u = UniformPoints.linkSeries L} :=
  UniformPoints.uniformPoints_eq _ hI hG hM₀ hshape htrap hreg hΓs hΓ₀ hΓ₂
    ((thirdClass_iff hE₀ (exists_le_of_shiftSet hadd hq hj₀ hpos)).1 hthird)

/-- **Theorem 5.84(3), second clause, at a focus that isolates `E_0` and adds along it with a gain
from a level** (case (2) of Lemma 5.83), from (H2) to (H4), as `uniformPoints_eq_of_stacksOn`. -/
theorem uniformPoints_eq_of_addsAlong {E₀ : Configuration Sym} (hE₀ : E₀.Free Set.univ)
    (hiso : Isolates q E₀) {κ σ₀ : ℝ≥0∞} (hadd : AddsAlong q E₀ κ σ₀)
    (hthird : (∃ t, weightsFocus q t) ∧ ¬Weights.IsBounded (weightsFocus q) ∧
      ¬(weightsFocus q).IsAbsorbing)
    {I : Set (UniformPoints.Interpretation q s)} (hI : ∀ T ∈ I, T.Snake atom)
    {G : Formula Sym} (hG : G.DistinctLeaves) {M₀ : Set (Series Sym)}
    (hM₀ : ∀ r ∈ M₀, IsScalar r) (hshape : UniformPoints.HasShapes atom I G M₀)
    (htrap : UniformPoints.HasTraps atom (shiftSystemOfAddsAlong hE₀ hiso hadd) I G M₀)
    {Γ : ℕ → Set (Series Sym)} (hreg : UniformPoints.HasRegisters atom I G Γ)
    (hΓs : ∀ m, ∀ g ∈ Γ m, IsScalar g) (hΓ₀ : (0 : Series Sym) ∈ Γ 0)
    (hΓ₂ : ∀ m, 0 < m → ∃ g ∈ Γ m, ∃ g' ∈ Γ m, g ≠ g') :
    UniformPoints.uniformPoints I G =
      {u | ∃ L, IsProofNet atom s G L ∧ u = UniformPoints.linkSeries L} :=
  UniformPoints.uniformPoints_eq _ hI hG hM₀ hshape htrap hreg hΓs hΓ₀ hΓ₂
    ((thirdClass_iff hE₀ hadd.exists_le).1 hthird)

end Readings

end Contraction.AtOne
