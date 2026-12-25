import TranscendentalSyntaxMathlib.ContractionSystems.BaseChange
import TranscendentalSyntaxMathlib.ContractionSystems.ContractionCorrespondence

/-!
# The contraction correspondence for marks in `k[τ]`

Paper II (Algebra) at main 67ceca11, Theorem 3.15, *Contraction correspondence* (ALG-022), for
marks in `k[τ]`, read in a field `L` that contains `k` (`k(τ)` for `k[τ]`), on the base change
`𝕂_L` (`baseChange`, `ContractionSystems/BaseChange.lean`). A groupoid `X` over `R_k` with weights
in `k` is a groupoid over the configurations of `𝕂_L`, with the same objects, configurations,
positions, families and matchings, and its weights read in `L`; its series `μ(X)` is that of `X`,
read in `L`, and the value `val(Γ)` of an interaction is that of `𝕂`, read in `L`.

* `configurationsMap L`: the groupoid of configurations of `𝕂` goes to that of `𝕂_L`, the same
  configurations and bijections.
* `GroupoidOver.baseChange L`: `X` over the configurations of `𝕂_L`, with its weights in `L`.
* `GroupoidOver.series_baseChange`: `μ(X)` of the base change is `μ(X)`, read in `L`.
* `GroupoidOver.famValue_baseChange`: under (C1) and (C2), the value `val(F, N)` of a matching of
  a family is that of `𝕂`, read in `L`.
* `GroupoidOver.seriesLog_coefficientwise_seriesExp_baseChange`: **Theorem 3.15** for marks in
  `L`, with infinitely many positions and `L` of characteristic `0`, under (C1)–(C3) of `𝕂`:
  `log cp_q e^{D_m} e^{μ(X)} = ∑_{[Γ]} m(N) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`, over the classes of the
  connected interactions `Γ = (F, N)` of `X` complete for `q` whose pairs have nonzero marks;
  their weight is `m(N) w(F)`
  (`GroupoidOver.connectedValued_baseChange_weight`) and their value the averaged value of `𝕂`
  (`GroupoidOver.connectedValued_baseChange_value`), so that under (C4) it is the class of the
  global contraction (`GroupoidOver.famValue_of_staged`), and under (C4) and (U) `0` or the class
  of one configuration, the residual (`GroupoidOver.famValue_of_unitary`), as for marks in `k`.

The package declarations used are `seriesExp` and `seriesLog`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`), `ValuedGroupoid.term` and
`ValuedGroupoid.coeff_series` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`),
`ValuedGroupoid.algebraSeries` (`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`),
`IndexedFamily` (`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`), `Selection`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`), `MultiplicityOperators.coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`),
`algebraSelectionExpectation` (`TranscendentalSyntaxMathlib/ContractionSystems/SelectionLaw.lean`),
`Configurations`, `ConfigurationHom` and `GroupoidOver` with `toValued`, `series` and
`FiniteInEachDegree` (`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`),
`GroupoidOver.FamPos`, `IsFamMatching`, `famMarks`, `isPlacement_placement`, `famValue` and
`famValue_eq` (`TranscendentalSyntaxMathlib/ContractionSystems/PlacedFamilies.lean`),
`GroupoidOver.ConnectedInteractions` and `connectedValued`
(`TranscendentalSyntaxMathlib/ContractionSystems/Interactions.lean`),
`GroupoidOver.seriesLog_coefficientwise_seriesExp`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionCorrespondence.lean`), and
`baseChange`, `TypesKept.baseChange`, `Natural.baseChange`, `Local.baseChange`, `classMap`,
`classMap_single`, `classRingHom`, `classRingHom_apply` and `averagedValue_baseChange`
(`TranscendentalSyntaxMathlib/ContractionSystems/BaseChange.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory PowerSeries MultiplicityOperators

universe u v

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)
  (L : Type*) [Field L] [Algebra k L]

/-- The groupoid of configurations `R_k` of `𝕂` goes to that of the base change `𝕂_L`: the same
configurations, and the same bijections of positions. -/
def configurationsMap : K.Configurations ⥤ (K.baseChange L).Configurations where
  obj C := ⟨C.conf⟩
  map f := ⟨ConfigurationHom.toEquiv (K := K) f, ConfigurationHom.exists_perm (K := K) f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace GroupoidOver

variable {K} {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

/-- **A groupoid over `R_k` with weights in `k`**, over the configurations of the base change
`𝕂_L`: the same objects, configurations and degrees, and the weights read in `L`. -/
noncomputable def baseChange : (K.baseChange L).GroupoidOver Y where
  proj := X.proj ⋙ K.configurationsMap L
  weight y := algebraMap k L (X.weight y)
  degree := X.degree
  weight_eq_of_hom f := congrArg (algebraMap k L) (X.weight_eq_of_hom f)
  degree_eq_of_hom := X.degree_eq_of_hom

variable {L} [Infinite Pos]

/-- **The series** `μ(X)` of the base change is `μ(X)`, read in `L`. -/
theorem series_baseChange (hX : X.FiniteInEachDegree) :
    (X.baseChange L).series = PowerSeries.map (K.classRingHom L) X.series := by
  refine PowerSeries.ext fun d => ?_
  rw [PowerSeries.coeff_map]
  change coeff d (X.baseChange L).toValued.series = K.classRingHom L (coeff d X.toValued.series)
  have hXL : Set.Finite {κ : IsoClasses Y | (X.baseChange L).toValued.degree κ.out = d} := hX d
  rw [ValuedGroupoid.coeff_series, ValuedGroupoid.coeff_series,
    finsum_mem_eq_finite_toFinset_sum _ hXL, finsum_mem_eq_finite_toFinset_sum _ (hX d), map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [ValuedGroupoid.term, ValuedGroupoid.term, classRingHom_apply, classMap_single, map_div₀,
    map_natCast]
  rfl

/-- Under (C1) and (C2), **the value** `val(F, N)` of a matching of a family, for the base change,
is that of `𝕂`, read in `L`. -/
theorem famValue_baseChange (h1 : K.TypesKept) (h2 : K.Natural) {F : IndexedFamily Y}
    {N : Finset (Sym2 (X.FamPos F))} (hN : X.IsFamMatching F N) :
    (X.baseChange L).famValue F N = K.classMap L (X.famValue F N) := by
  rw [X.famValue_eq h1 h2 ((X.baseChange L).isPlacement_placement F) hN]
  exact K.averagedValue_baseChange L _ _

/-- The connected interactions of the base change have the weight `m(N) w(F)`, with `w(F)` the
weight of the family in `k`, read in `L`. -/
theorem connectedValued_baseChange_weight (h1 : K.TypesKept) (h2 : K.Natural)
    (σ : Selection L Ty) (e : (X.baseChange L).ConnectedInteractions σ) :
    ((X.baseChange L).connectedValued h1.baseChange h2.baseChange σ).weight e =
      (X.baseChange L).famMarks σ.marks e.obj e.val.1.pairs *
        algebraMap k L (∏ v, X.weight (e.obj.member v)) := by
  rw [map_prod]
  rfl

/-- The connected interactions of the base change have as value the averaged value `val(Γ)` of
`𝕂`, read in `L`. -/
theorem connectedValued_baseChange_value (h1 : K.TypesKept) (h2 : K.Natural)
    (σ : Selection L Ty) (e : (X.baseChange L).ConnectedInteractions σ) :
    ((X.baseChange L).connectedValued h1.baseChange h2.baseChange σ).value e =
      K.classMap L (X.famValue e.obj e.val.1.pairs) :=
  X.famValue_baseChange h1 h2 e.val.2.1.1

variable [CharZero L]

/-- **Theorem 3.15** (ALG-022), *Contraction correspondence*, for marks in a field `L` that
contains `k`: in a linear contraction system with (C1)–(C3), for a selection `σ = (m, q)` with
marks in `L` and a groupoid `X` over `R_k` with finite hom-sets, weights in `k`, degrees at least
`1` and finitely many classes in each degree,
`log cp_q e^{D_m} e^{μ(X)} = ∑_{[Γ]} m(N) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)` in `Λ(𝕂_L)[[z]]`, with
`μ(X)` read in `L`, summed over the classes of the connected interactions `Γ = (F, N)` of `X`
complete for `q` whose pairs have nonzero marks, with the weights
`connectedValued_baseChange_weight` and the values `connectedValued_baseChange_value`. -/
theorem seriesLog_coefficientwise_seriesExp_baseChange (h1 : K.TypesKept) (h2 : K.Natural)
    (h3 : K.Local) (σ : Selection L Ty) [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) :
    seriesLog (coefficientwise ((K.baseChange L).algebraSelectionExpectation σ)
        (seriesExp (PowerSeries.map (K.classRingHom L) X.series))) =
      ((X.baseChange L).connectedValued h1.baseChange h2.baseChange σ).algebraSeries := by
  rw [← X.series_baseChange hX]
  exact (X.baseChange L).seriesLog_coefficientwise_seriesExp h1.baseChange h2.baseChange
    h3.baseChange σ hn hX

end GroupoidOver

end LinearContractionSystem

end Contraction
