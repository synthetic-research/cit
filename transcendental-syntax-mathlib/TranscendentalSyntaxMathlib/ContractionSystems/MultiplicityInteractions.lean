import TranscendentalSyntaxMathlib.ContractionSystems.Executions

/-!
# Staging counts free links, over the execution

Paper II (Algebra) at main 67ceca11, Corollary 5.12 (ALG-051), *Staging counts free links*, for
groupoids over `R_k` of a linear contraction system that satisfies (C1)–(C4) and (U), with
infinitely many positions, over a field of characteristic `0`: the sum runs over the classes of the
execution `Int_{|m|,R}(X)`, Paper I's execution of the selection `(|m|, R)`
(`GroupoidOver.Accepted`), each class with the weight `c_m(Γ) w(Γ)` and the class of its residual.
`StagingCounts.lean` gives the corollary over the connected interactions of the selection
`σ_R(m, |m|)`, with their values `val(Γ)`; here the classes of value `0` are dropped, and the others
are the accepted interactions, whose values are the classes of their residuals.

* `famLinkFactor_image`: an isomorphism of families keeps `c_m`.
* `isInteraction_multiplicitySelection_iff_selectionOn`: the interactions of `σ_R(m, |m|)` are
  those of the selection `(|m|, R)`, the matchings on `|m|` complete for `R ∩ 𝕋_{|m|}`.
* `acceptedToMultiplicity` and `acceptedToMultiplicityFullyFaithful`: `Int_{|m|,R}(X)` among the
  connected interactions of `σ_R(m, |m|)`, with the same families, links and morphisms.
* `multiplicityInteractionGroupoid`: `Int_{|m|,R}(X)` over `R_k` by the residual functor, with the
  weights `c_m(Γ) w(Γ)` and the degrees `n(Γ)`.
* `series_multiplicityInteractionGroupoid`: **Corollary 5.12** over the classes of
  `Int_{|m|,R}(X)`, `log E_{m,R}[e^{μ(X)}] = ∑_{[Γ]} c_m(Γ) w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`.
* `foldl_algebraExecution_series_multiplicityInteractionGroupoid`: the stages, with
  `m = 1_{A₁} + ⋯ + 1_{Aₙ}`; `famLinkFactor_accepted_indicator_add`: with two stages, on `A` and
  then on `B`, `c_m(Γ) = 2^{k(Γ)}` on `Int_{A ∪ B,R}(X)`, where `k(Γ)` is the number of free links
  of `Γ` on `A ∩ B`.

The package declarations used are:
* `LinearContractionSystem` with `TypesKept`, `Natural`, `Local`, `Staged` and `Unitary`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`);
* `GroupoidOver` with `toValued`, `series` and `FiniteInEachDegree`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`);
* `IndexedFamily` and `ValuedGroupoid.indexedFamilies`
  (`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`);
* `IndexedFamily.posMap_injective`, `IndexedFamily.PairProperty.pairSets_map_val` and
  `IndexedFamily.PairProperty.val_eq_map_of_hom`
  (`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`);
* `ValuedGroupoid.algebraTerm` (`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`);
* `ValuedGroupoid.comap`, `ValuedGroupoid.keeps_comap`,
  `ValuedGroupoid.algebraSeries_eq_of_fullyFaithful_of_term` and
  `ValuedGroupoid.algebraSeries_eq_series`
  (`TranscendentalSyntaxMathlib/Algebra/FullSubgroupoids.lean`);
* `IsFree` (`TranscendentalSyntaxMathlib/Algebra/Selections.lean`), `EdgeOn`
  (`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`) and `selectionOn`
  (`TranscendentalSyntaxMathlib/ContractionSystems/SelectionLaw.lean`);
* `GroupoidOver.FamPos`, `posMap`, `positionsFunctor`, `famTyp` and `famTyp_posMap`
  (`TranscendentalSyntaxMathlib/ContractionSystems/PlacedFamilies.lean`);
* `GroupoidOver.IsInteraction`, `ConnectedInteractions` and `connectedValued`
  (`TranscendentalSyntaxMathlib/ContractionSystems/Interactions.lean`);
* `GroupoidOver.isInteraction_selectionOn_iff`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionCorrespondence.lean`);
* `algebraExecution` (`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`);
* `MultiplicityOperators.indicator`, `support_indicator` and `support_add_nat`
  (`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`);
* `multiplicitySelection`, `algebraMultiplicityExecution`, `foldl_algebraExecution`,
  `GroupoidOver.famLinkFactor`, `isInteraction_multiplicitySelection_iff`,
  `famLinkFactor_indicator_add`, `constantCoeff_series`,
  `connectedValued_multiplicitySelection_weight` and
  `seriesLog_coefficientwise_algebraMultiplicityExpectation`
  (`TranscendentalSyntaxMathlib/ContractionSystems/StagingCounts.lean`);
* `GroupoidOver.Accepted`, `residualFunctor`, `pairs_eq_of_hom`, `isFamMatching_accepted`,
  `famValue_eq_single` and `famContract_ne_zero`
  (`TranscendentalSyntaxMathlib/ContractionSystems/Executions.lean`).

No core declaration is used.
-/

namespace Contraction

open Finset CategoryTheory PowerSeries MultiplicityOperators

universe u v

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] {K : LinearContractionSystem k Sym Ty Pos Conf}

namespace GroupoidOver

variable {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

/-- An isomorphism of families keeps `c_m`, the product of `m_f` over the free pairs. -/
theorem famLinkFactor_image (R : Set Ty) (m : Sym → ℕ) {F F' : IndexedFamily Y} (f : F ⟶ F')
    (N : Finset (Sym2 (X.FamPos F))) :
    X.famLinkFactor R m F' (N.image (Sym2.map (X.posMap f))) = X.famLinkFactor R m F N := by
  rw [famLinkFactor, Finset.prod_image fun P _ Q _ h =>
    Sym2.map.injective (IndexedFamily.posMap_injective (S := X.positionsFunctor) f) h]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [Sym2.map_map]
  congr 2
  funext x
  exact X.famTyp_posMap f x

variable [CharZero k]

/-- The interactions of `σ_R(m, |m|)` are those of the selection `(|m|, R)`: the matchings on
`|m|` complete for `R ∩ 𝕋_{|m|}`. -/
theorem isInteraction_multiplicitySelection_iff_selectionOn (R : Set Ty) (m : Sym → ℕ)
    (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) :
    X.IsInteraction (K.multiplicitySelection R m) F N ↔
      X.IsInteraction (K.selectionOn (Function.support m) R) F N := by
  rw [isInteraction_multiplicitySelection_iff, isInteraction_selectionOn_iff]

variable [Infinite Pos] (R : Set Ty) (m : Sym → ℕ)

/-- `Int_{|m|,R}(X)` among the connected interactions of `σ_R(m, |m|)`: an accepted interaction
of the selection `(|m|, R)` is a connected interaction of `σ_R(m, |m|)`, with the same family, links
and morphisms. -/
noncomputable def acceptedToMultiplicity :
    X.Accepted (Function.support m) R ⥤ X.ConnectedInteractions (K.multiplicitySelection R m) where
  obj a := Functor.elementsMk _ a.1.obj
    ⟨a.1.val.1, (X.isInteraction_multiplicitySelection_iff_selectionOn R m _ _).2 a.1.val.2.1,
      a.1.val.2.2⟩
  map g := ⟨g.hom.hom, Subtype.ext
    ((IndexedFamily.PairProperty.pairSets_map_val _ _ _).trans
      (IndexedFamily.PairProperty.val_eq_map_of_hom g.hom).symm)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The reading of `Int_{|m|,R}(X)` among the connected interactions of `σ_R(m, |m|)` is full and
faithful. -/
noncomputable def acceptedToMultiplicityFullyFaithful :
    (X.acceptedToMultiplicity R m).FullyFaithful where
  preimage g := InducedCategory.homMk ⟨g.hom, Subtype.ext
    ((IndexedFamily.PairProperty.pairSets_map_val _ _ _).trans
      (IndexedFamily.PairProperty.val_eq_map_of_hom g).symm)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- **`Int_{|m|,R}(X)` with the weights of the stages**, under (C2) and (U): the execution of the
selection `(|m|, R)`, over `R_k` by the residual functor, with the weight `c_m(Γ) w(Γ)`, where
`c_m(Γ)` is the product of `m_f` over the free links of `Γ`, and the degree `n(Γ)`. -/
noncomputable def multiplicityInteractionGroupoid (h2 : K.Natural) (hU : K.Unitary) :
    K.GroupoidOver (X.Accepted (Function.support m) R) where
  proj := X.residualFunctor h2 hU (Function.support m) R
  weight a := (X.famLinkFactor R m a.1.obj a.1.val.1.pairs : k) *
    X.toValued.indexedFamilies.weight a.1.obj
  degree a := X.toValued.indexedFamilies.degree a.1.obj
  weight_eq_of_hom {a a'} g := by
    have h : X.famLinkFactor R m a'.1.obj a'.1.val.1.pairs =
        X.famLinkFactor R m a.1.obj a.1.val.1.pairs := by
      rw [X.pairs_eq_of_hom g.hom, X.famLinkFactor_image]
    exact congrArg₂ (fun (c : ℕ) (w : k) => (c : k) * w) h
      (X.toValued.indexedFamilies.weight_eq_of_hom g.hom.hom)
  degree_eq_of_hom g := X.toValued.indexedFamilies.degree_eq_of_hom g.hom.hom

/-- **Corollary 5.12** (ALG-051), *Staging counts free links*, over the execution: for a linear
contraction system with (C1)–(C4) and (U), infinitely many positions, over a field of
characteristic `0`, and a groupoid `X` over `R_k` with finite hom-sets, degrees at least `1` and
finitely many classes in each degree,
`log E_{m,R}[e^{μ(X)}] = ∑_{[Γ]} c_m(Γ) w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`, summed over the classes of
`Int_{|m|,R}(X)`. -/
theorem series_multiplicityInteractionGroupoid (h1 : K.TypesKept) (h2 : K.Natural)
    (h3 : K.Local) (h4 : K.Staged) (hU : K.Unitary) [∀ y y' : Y, Finite (y ⟶ y')]
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    (X.multiplicityInteractionGroupoid R m h2 hU).series =
      K.algebraMultiplicityExecution R m X.series := by
  have hI : ∀ e, (X.connectedValued h1 h2 (K.multiplicitySelection R m)).algebraTerm e ≠ 0 →
      ∃ a, Nonempty ((X.acceptedToMultiplicity R m).obj a ⟶ e) := fun e he => by
    have hv : (X.connectedValued h1 h2 (K.multiplicitySelection R m)).value e ≠ 0 := fun h0 =>
      he (by rw [ValuedGroupoid.algebraTerm, h0, smul_zero])
    exact ⟨⟨Functor.elementsMk _ e.obj
      ⟨e.val.1, (X.isInteraction_multiplicitySelection_iff_selectionOn R m _ _).1 e.val.2.1,
        e.val.2.2⟩, X.famContract_ne_zero h1 h4 e.val.2.1.1 hv⟩, ⟨𝟙 _⟩⟩
  rw [algebraMultiplicityExecution,
    X.seriesLog_coefficientwise_algebraMultiplicityExpectation h1 h2 h3 R m hn hX,
    ValuedGroupoid.algebraSeries_eq_of_fullyFaithful_of_term
      (ValuedGroupoid.keeps_comap (X.connectedValued h1 h2 (K.multiplicitySelection R m))
        (X.acceptedToMultiplicity R m))
      (X.acceptedToMultiplicityFullyFaithful R m) hI]
  exact (ValuedGroupoid.algebraSeries_eq_series
    (X := (X.multiplicityInteractionGroupoid R m h2 hU).toValued)
    (X' := (X.connectedValued h1 h2 (K.multiplicitySelection R m)).comap
      (X.acceptedToMultiplicity R m))
    (fun a => X.connectedValued_multiplicitySelection_weight h1 h2 R m
      ((X.acceptedToMultiplicity R m).obj a)) (fun _ => rfl)
    fun a => X.famValue_eq_single h1 h4 hU (X.isFamMatching_accepted a) a.2).symm

/-- **Corollary 5.12, in particular** (ALG-051), over the execution: under (C1)–(C4) and (U),
executing `μ(X)` relative to `R` in stages on `A₁, …, Aₙ` is the case `m = 1_{A₁} + ⋯ + 1_{Aₙ}`,
summed over the classes of `Int_{|m|,R}(X)`. -/
theorem foldl_algebraExecution_series_multiplicityInteractionGroupoid (h1 : K.TypesKept)
    (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) (hU : K.Unitary) (As : List (Set Sym))
    [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    As.foldl (fun T B => K.algebraExecution R B T) X.series =
      (X.multiplicityInteractionGroupoid R (As.map indicator).sum h2 hU).series := by
  rw [K.foldl_algebraExecution h1 h2 h4 R As (X.constantCoeff_series hn),
    X.series_multiplicityInteractionGroupoid R _ h1 h2 h3 h4 hU hn hX]

omit [CharZero k] in
open Classical in
/-- **Corollary 5.12, two stages** (ALG-051), over the execution: with two stages, on `A` and then
on `B`, an accepted interaction `Γ` of `Int_{A ∪ B,R}(X)` has `c_m(Γ) = 2^{k(Γ)}`, where `k(Γ)` is
the number of its free links on `A ∩ B`. -/
theorem famLinkFactor_accepted_indicator_add (A B : Set Sym)
    (a : X.Accepted (Function.support (indicator A + indicator B)) R) :
    X.famLinkFactor R (indicator A + indicator B) a.1.obj a.1.val.1.pairs =
      2 ^ (a.1.val.1.pairs.filter fun P => IsFree R (P.map (X.famTyp a.1.obj)) ∧
        K.EdgeOn (A ∩ B) (P.map (X.famTyp a.1.obj))).card := by
  have hN := ((X.isInteraction_selectionOn_iff _ R a.1.obj a.1.val.1.pairs).1 a.1.val.2.1).2.2
  have hs : Function.support (indicator A + indicator B) = A ∪ B := by
    rw [support_add_nat, support_indicator, support_indicator]
  exact X.famLinkFactor_indicator_add R A B fun P hP =>
    (congrArg (fun S => K.EdgeOn S (P.map (X.famTyp a.1.obj))) hs).mp (hN P hP)

end GroupoidOver

end LinearContractionSystem

end Contraction
