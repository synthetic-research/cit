import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ProgPolars
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.UniformProofNets

/-!
# The foci `F_fin`, `F_GoI` and `F_set` at 1, and mix nets

Paper III (Logic) at main f3ba9872: three of the five foci of Definition 3.2 (LOG-015, Section
3.1), on the series at 1, and the second sentence of Lemma 5.3 (LOG-048, Section 5, the paragraph
"Uniform points", before Section 5.1) at each of them.

**The foci.** A focus is a predicate on the scalars, the series at 1 without literals
(Definition 2.5, LOG-005, with weights in `[0, ∞]`, infinite ones included). As `RecAccepts`
does for `F_rec`, the three foci are read on all the series at 1; for a series `s`:
* `F_fin(s) := (aug(s) < ∞)` (`FinAccepts`), with the augmentation `aug(s) = Σ_E s(E)`
  (`Series.augmentation`);
* `F_GoI(s) := (0 < s([ ]) < ∞)` (`GoIAccepts`), where `s([ ])` is the weight in `s` of the empty
  configuration `[ ]`, the unit `1` of the configurations;
* `F_set(s) := (λ : (0, ∞]) × (s = λ [ ])` (`SetAccepts`), where `[ ]` is the series with the
  weight `1` at the empty configuration (`Series.emptyConfiguration`); equivalently, `s` has the
  weight `λ` at `[ ]` and `0` elsewhere (`setAccepts_iff`).

On the scalars of Prog at 1, each predicate gives a focus (`scalarFocus`), and these are the foci
`Weights.finFocus`, `Weights.goiFocus` and `Weights.setFocus` of `Connections/FiveFoci.lean`, read
through the weights of a scalar on the configurations without literals (`scalarWeights`), with the
empty configuration (`LiteralFree.empty`) for their point `e` (`scalarFocus_finAccepts`,
`scalarFocus_goiAccepts`, `scalarFocus_setAccepts`). Only the values of the predicates on the
series without literals matter (`scalarFocus_congr`).

**Sums.** The three foci accept sums (`AcceptsSums`), as Lemma 5.3 says: `aug(s + s') = aug(s) +
aug(s')`, `(s + s')([ ]) = s([ ]) + s'([ ])` and `λ [ ] + λ' [ ] = (λ + λ') [ ]`
(`finAccepts_acceptsSums`, `goiAccepts_acceptsSums`, `setAccepts_acceptsSums`).

**Mix nets.** So, at each of the three foci, the series of a mix net of a formula is a uniform
point of the formula for every class of interpretations by tight types
(`IsMixNet.linkingSeries_mem_uniformPoints_finAccepts`,
`IsMixNet.linkingSeries_mem_uniformPoints_goiAccepts`,
`IsMixNet.linkingSeries_mem_uniformPoints_setAccepts`), from
`IsMixNet.linkingSeries_mem_uniformPoints`. As there, the lemma is stated for tight types, where
the paper states it for interval types, hence for tight types.

Core declarations used: `Sign` (from `Interactions.Sign`). Package declarations used: `Series`,
`Series.augmentation` (from `AtOne.Series`); `Series.single`, `Series.emptyConfiguration` (from
`AtOne.Scalars`); `Configuration.free_one` (from `ConfigurationAlgebra.Algebra`); `SortedSeries`
(from `AtOne.Prog.Rules`); `LiteralFree`, `scalarSeries`, `scalarWeights`, `scalarWeights_apply`,
`free_of_scalarSeries_ne_zero` (from `Records`); `scalarFocus`, `scalarFocus_congr` (from
`ProgPolars`); `Prog.focusOf` (from `Connections/ProgTypes.lean`); `Weights.aug`,
`Weights.finFocus`, `Weights.goiFocus`, `Weights.setFocus` (from `Connections/FiveFoci.lean`);
`Formula` (from `Switchings`); `IsMixNet` (from `Linkings`); `AcceptsSums`, `linkingSeries` (from
`UniformProofs`); `Interpretation`, `tightInterpretations`, `uniformPoints` (from
`Interpretations`); `RecAccepts` (from `AtomTests`); `IsMixNet.linkingSeries_mem_uniformPoints`
(from `UniformProofNets`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open CategoryTheory MonoidalCategory Contraction.Logic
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

/-! ## The foci on the scalars of Prog at 1 -/

section Prog

variable {Sym : Type u}

/-- The empty configuration `[ ]`, a configuration without literals. -/
def LiteralFree.empty : LiteralFree Sym :=
  ⟨1, Configuration.free_one _⟩

/-- **`F_fin` on the scalars of Prog at 1** (Paper III (Logic) at main f3ba9872, Definition 3.2,
LOG-015): the focus of `FinAccepts` is `Weights.finFocus` on the weights of the scalars on the
configurations without literals. -/
theorem scalarFocus_finAccepts :
    scalarFocus (FinAccepts (Sym := Sym)) =
      Prog.focusOf (Series := SortedSeries Sym) (Weights.finFocus ∘ scalarWeights) := by
  funext s
  refine propext ?_
  have h : Function.support (scalarSeries s.series) ⊆ {E | E.Free Set.univ} :=
    fun _ hE => free_of_scalarSeries_ne_zero hE
  change (∑' E, scalarSeries s.series E) < ∞ ↔
    (∑' E : LiteralFree Sym, scalarWeights s.series E) < ∞
  rw [← tsum_subtype_eq_of_support_subset h]
  rfl

/-- **`F_GoI` on the scalars of Prog at 1** (Paper III (Logic) at main f3ba9872, Definition 3.2,
LOG-015): the focus of `GoIAccepts` is `Weights.goiFocus` at the empty configuration, on the
weights of the scalars on the configurations without literals. -/
theorem scalarFocus_goiAccepts :
    scalarFocus (GoIAccepts (Sym := Sym)) =
      Prog.focusOf (Series := SortedSeries Sym)
        (Weights.goiFocus LiteralFree.empty ∘ scalarWeights) :=
  rfl

open Classical in
/-- **`F_set` on the scalars of Prog at 1** (Paper III (Logic) at main f3ba9872, Definition 3.2,
LOG-015): the focus of `SetAccepts` is `Weights.setFocus` at the empty configuration, on the
weights of the scalars on the configurations without literals. -/
theorem scalarFocus_setAccepts :
    scalarFocus (SetAccepts (Sym := Sym)) =
      Prog.focusOf (Series := SortedSeries Sym)
        (Weights.setFocus LiteralFree.empty ∘ scalarWeights) := by
  funext s
  refine propext ?_
  change SetAccepts (scalarSeries s.series) ↔
    ∃ c, 0 < c ∧ scalarWeights s.series = Pi.single LiteralFree.empty c
  rw [setAccepts_iff]
  refine exists_congr fun c => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · funext E
    rw [scalarWeights_apply, h, Pi.single_apply]
    simp [Series.single, LiteralFree.empty, Subtype.ext_iff]
  · funext E
    by_cases hE : E.Free Set.univ
    · have hw := congrFun h ⟨E, hE⟩
      rw [scalarWeights_apply, Pi.single_apply] at hw
      rw [hw]
      simp [Series.single, LiteralFree.empty, Subtype.ext_iff]
    · have h0 : scalarSeries s.series E = 0 := by
        by_contra hne
        exact hE (free_of_scalarSeries_ne_zero hne)
      have hne : E ≠ 1 := by
        rintro rfl
        exact hE (Configuration.free_one _)
      simp [h0, Series.single, hne]

end Prog

/-! ## The three foci accept sums -/

section Sums

variable {Sym : Type u}

/-- **`F_fin` accepts sums** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048, as its
second sentence notes; the focus is that of Definition 3.2, LOG-015): `aug(a + b) = aug(a) +
aug(b)`. -/
theorem finAccepts_acceptsSums : AcceptsSums (FinAccepts (Sym := Sym)) := by
  intro a b ha hb
  change (∑' E, (a E + b E)) < ∞
  rw [tsum_add]
  exact ENNReal.add_lt_top.2 ⟨ha, hb⟩

/-- **`F_GoI` accepts sums** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048, as its
second sentence notes; the focus is that of Definition 3.2, LOG-015): `(a + b)([ ]) = a([ ]) +
b([ ])`. -/
theorem goiAccepts_acceptsSums : AcceptsSums (GoIAccepts (Sym := Sym)) := by
  intro a b ha hb
  exact ⟨lt_of_lt_of_le ha.1 le_self_add, ENNReal.add_lt_top.2 ⟨ha.2, hb.2⟩⟩

/-- **`F_set` accepts sums** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048, as its
second sentence notes; the focus is that of Definition 3.2, LOG-015): `λ [ ] + λ' [ ] =
(λ + λ') [ ]`. -/
theorem setAccepts_acceptsSums : AcceptsSums (SetAccepts (Sym := Sym)) := by
  rintro a b ⟨c, hc, rfl⟩ ⟨d, -, rfl⟩
  exact ⟨c + d, lt_of_lt_of_le hc le_self_add, (add_smul c d _).symm⟩

end Sums

/-! ## Mix nets at the three foci -/

section MixNets

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v} {o : Sym} {atom : Sym → Atom}
  {s : Sym → Sign} {C : Set (Interpretation Atom Sym)} {F : Formula Sym} {L : Finset (Sym × Sym)}

/-- **Mix nets are uniform at `F_fin`** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048,
its second sentence, at the focus `F_fin` of Definition 3.2, LOG-015), for tight types: the series
of a mix net of `F` is a uniform point of `F` at `F_fin` for every class of interpretations by
tight types. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsMixNet.linkingSeries_mem_uniformPoints_finAccepts
    (hC : C ⊆ tightInterpretations o) (h : IsMixNet atom s F L) :
    linkingSeries L ∈ uniformPoints FinAccepts o atom s C F :=
  h.linkingSeries_mem_uniformPoints finAccepts_acceptsSums hC

/-- **Mix nets are uniform at `F_GoI`** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048,
its second sentence, at the focus `F_GoI` of Definition 3.2, LOG-015), for tight types: the series
of a mix net of `F` is a uniform point of `F` at `F_GoI` for every class of interpretations by
tight types. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsMixNet.linkingSeries_mem_uniformPoints_goiAccepts
    (hC : C ⊆ tightInterpretations o) (h : IsMixNet atom s F L) :
    linkingSeries L ∈ uniformPoints GoIAccepts o atom s C F :=
  h.linkingSeries_mem_uniformPoints goiAccepts_acceptsSums hC

/-- **Mix nets are uniform at `F_set`** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048,
its second sentence, at the focus `F_set` of Definition 3.2, LOG-015), for tight types: the series
of a mix net of `F` is a uniform point of `F` at `F_set` for every class of interpretations by
tight types. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsMixNet.linkingSeries_mem_uniformPoints_setAccepts
    (hC : C ⊆ tightInterpretations o) (h : IsMixNet atom s F L) :
    linkingSeries L ∈ uniformPoints SetAccepts o atom s C F :=
  h.linkingSeries_mem_uniformPoints setAccepts_acceptsSums hC

end MixNets

end Contraction.AtOne
