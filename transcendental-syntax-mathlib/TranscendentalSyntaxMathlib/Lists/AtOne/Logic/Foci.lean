import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.OneSetModel
import TranscendentalSyntaxMathlib.UniformPoints.Soundness

/-!
# The foci `F_fin`, `F_GoI` and `F_set` at 1

Paper III (Logic) at main f3ba9872: three of the five foci of Definition 3.2 (LOG-015, Section
3.1), on the series at 1, and the fact, which the second sentence of Lemma 5.3 (LOG-048, Section
5, the paragraph "Uniform points", before Section 5.1) notes, that they accept sums.

**The foci.** A focus is a predicate on the scalars, the series at 1 without literals
(Definition 2.5, LOG-005, with weights in `[0, ∞]`, infinite ones included). As `RecAccepts`
(in `AtomTests`) does for `F_rec`, the three foci are read on all the series at 1; for a series
`s`:
* `F_fin(s) := (aug(s) < ∞)` (`FinAccepts`), with the augmentation `aug(s) = Σ_E s(E)`
  (`Series.augmentation`);
* `F_GoI(s) := (0 < s([ ]) < ∞)` (`GoIAccepts`), where `s([ ])` is the weight in `s` of the empty
  configuration `[ ]`, the unit `1` of the configurations;
* `F_set(s) := (λ : (0, ∞]) × (s = λ [ ])` (`SetAccepts`), where `[ ]` is the series with the
  weight `1` at the empty configuration (`Series.emptyConfiguration`); equivalently, `s` has the
  weight `λ` at `[ ]` and `0` elsewhere (`setAccepts_iff`).

On the scalars of Prog at 1, these are the foci `Weights.finFocus`, `Weights.goiFocus` and
`Weights.setFocus` of `Connections/FiveFoci.lean`; `ProgFoci` proves it.

**Sums.** The three foci accept sums (`UniformPoints.AcceptsSums`, read on the series at 1
through the model `instOneSetExecution`: the focus accepts the sum of two scalars that it
accepts), as Lemma 5.3 says: `aug(s + s') = aug(s) + aug(s')`, `(s + s')([ ]) = s([ ]) +
s'([ ])` and `λ [ ] + λ' [ ] = (λ + λ') [ ]`, for all series `s` and `s'`
(`finAccepts_acceptsSums`, `goiAccepts_acceptsSums`, `setAccepts_acceptsSums`). So, at each of
them, the series of a mix net of a formula is a uniform point of the formula for every class of
interpretations by tight types; `NetPoints` proves it.

Package declarations used: `Series`, `Series.augmentation` (from `AtOne.Series`); `Series.single`,
`Series.emptyConfiguration` (from `AtOne.Scalars`); `instOneSetExecution` (from `OneSetModel`);
`UniformPoints.AcceptsSums` (from `UniformPoints/Soundness.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open scoped ENNReal

universe u v

/-! ## The three foci on the series at 1 -/

section Foci

variable {Sym : Type u}

/-- **`F_fin`** (Paper III (Logic) at main f3ba9872, Definition 3.2, LOG-015), read on the series
at 1: the augmentation `aug(s)`, the sum of the weights of `s`, is finite. -/
def FinAccepts (s : Series Sym) : Prop :=
  s.augmentation < ∞

/-- **`F_GoI`** (Paper III (Logic) at main f3ba9872, Definition 3.2, LOG-015), read on the series
at 1: `0 < s([ ]) < ∞`, where `s([ ])` is the weight in `s` of the empty configuration `[ ]`. -/
def GoIAccepts (s : Series Sym) : Prop :=
  0 < s 1 ∧ s 1 < ∞

/-- **`F_set`** (Paper III (Logic) at main f3ba9872, Definition 3.2, LOG-015), read on the series
at 1: `s = λ [ ]` for some `λ ∈ (0, ∞]`, where `[ ]` is the series with the weight `1` at the empty
configuration. -/
def SetAccepts (s : Series Sym) : Prop :=
  ∃ c : ℝ≥0∞, 0 < c ∧ s = c • Series.emptyConfiguration

/-- `λ [ ]` has the weight `λ` at the empty configuration and `0` elsewhere. -/
theorem smul_emptyConfiguration (c : ℝ≥0∞) :
    c • (Series.emptyConfiguration : Series Sym) = Series.single 1 c := by
  funext E
  by_cases h : E = 1 <;> simp [Series.emptyConfiguration, Series.single, h]

/-- `F_set` accepts `s` exactly when `s` has a weight `λ ∈ (0, ∞]` at the empty configuration
and `0` elsewhere. -/
theorem setAccepts_iff {s : Series Sym} :
    SetAccepts s ↔ ∃ c : ℝ≥0∞, 0 < c ∧ s = Series.single 1 c := by
  simp only [SetAccepts, smul_emptyConfiguration]

end Foci

/-! ## The three foci accept sums -/

section Sums

variable {Sym : Type u} [DecidableEq Sym]

/-- **`F_fin` accepts sums** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048, as its
second sentence notes; the focus is that of Definition 3.2, LOG-015): `aug(a + b) = aug(a) +
aug(b)`. -/
theorem finAccepts_acceptsSums : UniformPoints.AcceptsSums (FinAccepts (Sym := Sym)) := by
  intro a b _ _ ha hb
  change (∑' E, (a E + b E)) < ∞
  rw [tsum_add]
  exact ENNReal.add_lt_top.2 ⟨ha, hb⟩

/-- **`F_GoI` accepts sums** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048, as its
second sentence notes; the focus is that of Definition 3.2, LOG-015): `(a + b)([ ]) = a([ ]) +
b([ ])`. -/
theorem goiAccepts_acceptsSums : UniformPoints.AcceptsSums (GoIAccepts (Sym := Sym)) := by
  intro a b _ _ ha hb
  exact ⟨lt_of_lt_of_le ha.1 le_self_add, ENNReal.add_lt_top.2 ⟨ha.2, hb.2⟩⟩

/-- **`F_set` accepts sums** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048, as its
second sentence notes; the focus is that of Definition 3.2, LOG-015): `λ [ ] + λ' [ ] =
(λ + λ') [ ]`. -/
theorem setAccepts_acceptsSums : UniformPoints.AcceptsSums (SetAccepts (Sym := Sym)) := by
  rintro a b - - ⟨c, hc, rfl⟩ ⟨d, -, rfl⟩
  exact ⟨c + d, lt_of_lt_of_le hc le_self_add, (add_smul c d _).symm⟩

end Sums

end Contraction.AtOne
