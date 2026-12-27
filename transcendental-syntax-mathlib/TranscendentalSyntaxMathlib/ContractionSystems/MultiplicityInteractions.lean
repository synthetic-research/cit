import TranscendentalSyntaxMathlib.ContractionSystems.SolvableInteractions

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
  connected interactions of `σ_R(m, |m|)`, with the same families, links and morphisms
  (`IndexedFamily.PairProperty.elementsMap`).
* `multiplicityInteractionGroupoid`: `Int_{|m|,R}(X)` over `R_k` by the residual functor, with the
  weights `c_m(Γ) w(Γ)` and the degrees `n(Γ)`.
* `series_multiplicityInteractionGroupoid`: **Corollary 5.12** over the classes of
  `Int_{|m|,R}(X)`, `log E_{m,R}[e^{μ(X)}] = ∑_{[Γ]} c_m(Γ) w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`.
* `foldl_algebraExecution_series_multiplicityInteractionGroupoid`: the stages, with
  `m = 1_{A₁} + ⋯ + 1_{Aₙ}`; `famLinkFactor_accepted_indicator_add`: with two stages, on `A` and
  then on `B`, `c_m(Γ) = 2^{k(Γ)}` on `Int_{A ∪ B,R}(X)`, where `k(Γ)` is the number of free links
  of `Γ` on `A ∩ B`.
* **Corollary 5.12 through Lemma 4.8, as the paper derives it.** `natMultiplicitySelection R m`:
  the selection `σ_R(m, |m|)` with its marks in `ℕ`. Read in `k` it is `σ_R(m, |m|)`
  (`castMarks_natMultiplicitySelection`), and its `σ̄` is that of `(|m|, R)`
  (`truncMarks_natMultiplicitySelection`), so Paper I's execution `Int_σ̄(X)` is `Int_{|m|,R}(X)`
  (`natMultiplicityExecutionEquivAccepted`). Along this equivalence the sum of Corollary 5.12 is
  that of Lemma 4.8(5), with no finiteness asked
  (`series_multiplicityInteractionGroupoid_eq_markedExecution`), so it is `μ(Int_σ(X))`
  (`series_multiplicityInteractionGroupoid_eq_executionGroupoid`); Lemma 4.8(3) gives
  `log E_{m,R}[e^{μ(X)}] = μ(Int_σ(X))`
  (`algebraMultiplicityExecution_eq_series_executionGroupoid`); and the two together give the
  corollary by this route
  (`series_multiplicityInteractionGroupoid_eq_algebraMultiplicityExecution`).

The package declarations used are:
* `LinearContractionSystem` with `TypesKept`, `Natural`, `Local`, `Staged` and `Unitary`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`);
* `GroupoidOver` with `toValued`, `series` and `FiniteInEachDegree`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`);
* `GroupoidOver` with its fields (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`);
* `IndexedFamily` and `ValuedGroupoid.indexedFamilies`
  (`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`);
* `IndexedFamily.posMap_injective`, `IndexedFamily.MarkedPairs` with its fields,
  `IndexedFamily.PairProperty.connected`, `IndexedFamily.PairProperty.elementsMap` and
  `IndexedFamily.PairProperty.elementsMapFullyFaithful`
  (`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`);
* `ValuedGroupoid.algebraTerm` (`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`);
* `ValuedGroupoid` with its fields, `series`, `series_eq_of_fullyFaithful` and `Keeps.mk`
  (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`);
* `FullSubgroupoid.incl`, `FullSubgroupoid.fullyFaithfulIncl`, `ValuedGroupoid.comap`,
  `ValuedGroupoid.keeps_comap`, `ValuedGroupoid.algebraSeries_eq_of_fullyFaithful_of_term` and
  `ValuedGroupoid.algebraSeries_eq_series`
  (`TranscendentalSyntaxMathlib/Algebra/FullSubgroupoids.lean`);
* `Selection` with `mk`, its fields, `ext` and `castMarks`, and `IsFree`
  (`TranscendentalSyntaxMathlib/Algebra/Selections.lean`), `EdgeOn` and `typesOn`
  (`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`), and `selectionOn`
  and `algebraSelectionExpectation`
  (`TranscendentalSyntaxMathlib/ContractionSystems/SelectionLaw.lean`);
* `GroupoidOver.FamPos`, `posMap`, `positionsFunctor`, `famTyp` and `famTyp_posMap`
  (`TranscendentalSyntaxMathlib/ContractionSystems/PlacedFamilies.lean`);
* `GroupoidOver.IsInteraction`, `interactionProperty`, `ConnectedInteractions` and
  `connectedValued` (`TranscendentalSyntaxMathlib/ContractionSystems/Interactions.lean`);
* `GroupoidOver.isInteraction_selectionOn_iff`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionCorrespondence.lean`);
* `classOf` (`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`);
* `algebraMultiplicityExpectation`
  (`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`);
* `algebraExecution` (`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`);
* `MultiplicityOperators.indicator`, `support_indicator` and `support_add_nat`
  (`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`);
* `multiplicitySelection`, `multiplicitySelection_marks`, `linkFactor`, `linkFactor_ne_zero`,
  `algebraMultiplicityExpectation_eq_algebraSelectionExpectation`, `algebraMultiplicityExecution`,
  `foldl_algebraExecution`, `GroupoidOver.famLinkFactor`, `famMarks_multiplicitySelection`,
  `isInteraction_multiplicitySelection_iff`, `famLinkFactor_indicator_add`, `constantCoeff_series`,
  `connectedValued_multiplicitySelection_weight` and
  `seriesLog_coefficientwise_algebraMultiplicityExpectation`
  (`TranscendentalSyntaxMathlib/ContractionSystems/StagingCounts.lean`);
* `GroupoidOver.Accepted`, `residualFunctor`, `pairs_eq_of_hom`, `isFamMatching_accepted`,
  `famValue_eq_single` and `famContract_ne_zero`
  (`TranscendentalSyntaxMathlib/ContractionSystems/Executions.lean`);
* `Selection.truncMarks`, `Selection.truncMarks_marks`, `GroupoidOver.familyGroupoid`, `posEdge`,
  `famPairs`, `famMarks_famPairs`, `famResidual_famPairs`, `Execution`, `executionGroupoid`,
  `series_executionGroupoid`, `markedExecution`, `markedExecution_weight`,
  `series_executionGroupoid_eq_markedExecution`, and `GroupoidOver.MarkedMatching` with its fields
  (`TranscendentalSyntaxMathlib/ContractionSystems/SelectionGroupoids.lean`);
* `Selection.supportMarks`, `supportMarks_selectionOn`, `GroupoidOver.executionCastEquiv` and
  `GroupoidOver.executionEquivAccepted`
  (`TranscendentalSyntaxMathlib/ContractionSystems/SolvableInteractions.lean`).

The list gives the package declarations that the code writes; the module's terms also contain
others, which are not listed: instances, fields and constructors that Lean fills in, and
declarations in the statements of those listed or in the definitions that Lean unfolds. No core
declaration is used.
-/

namespace Contraction

open Finset CategoryTheory PowerSeries MultiplicityOperators

universe u v

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] {K : LinearContractionSystem k Sym Ty Pos Conf}

/-! ## The selection `σ_R(m, |m|)` with its marks in `ℕ` -/

variable (K) in
open Classical in
/-- **The selection `σ_R(m, |m|)` with its marks in `ℕ`** (Definition 5.4(4), ALG-045), as
Lemma 4.8 reads a selection: on a pair on `|m|`, its factor in `c_m`, `m_f` on a free pair on `f`
and `1` on a forced one; `0` on the other pairs; and the required types `R ∩ 𝕋_{|m|}`. -/
noncomputable def natMultiplicitySelection (R : Set Ty) (m : Sym → ℕ) : Selection ℕ Ty :=
  ⟨fun e => if K.EdgeOn (Function.support m) e then K.linkFactor R m e else 0,
    R ∩ K.typesOn (Function.support m)⟩

/-- Read in `k`, the selection `σ_R(m, |m|)` with its marks in `ℕ` is `σ_R(m, |m|)`. -/
theorem castMarks_natMultiplicitySelection (R : Set Ty) (m : Sym → ℕ) :
    Selection.castMarks k (K.natMultiplicitySelection R m) = K.multiplicitySelection R m := by
  classical
  refine Selection.ext (funext fun e => ?_) rfl
  rw [multiplicitySelection_marks]
  change ((if K.EdgeOn (Function.support m) e then K.linkFactor R m e else 0 : ℕ) : k) = _
  split_ifs <;> simp

/-- **`σ̄` of `σ_R(m, |m|)` is that of the selection `(|m|, R)`**: one mark on each pair on `|m|`,
whose factor in `c_m` is not `0`, and the required types `R ∩ 𝕋_{|m|}`. -/
theorem truncMarks_natMultiplicitySelection (R : Set Ty) (m : Sym → ℕ) :
    (K.natMultiplicitySelection R m).truncMarks =
      (K.selectionOn (Function.support m) R).supportMarks := by
  classical
  rw [supportMarks_selectionOn]
  refine Selection.ext (funext fun e => ?_) rfl
  rw [Selection.truncMarks_marks]
  change min (if K.EdgeOn (Function.support m) e then K.linkFactor R m e else 0) 1 =
    ({e | K.EdgeOn (Function.support m) e}.indicator 1 : Sym2 Ty → ℕ) e
  by_cases h : K.EdgeOn (Function.support m) e
  · rw [ite_eq_left h, Set.indicator_of_mem (show e ∈ {e | K.EdgeOn (Function.support m) e} from h),
      Pi.one_apply, min_eq_right (Nat.one_le_iff_ne_zero.2 (K.linkFactor_ne_zero h))]
  · rw [ite_eq_right h, Nat.zero_min,
      Set.indicator_of_notMem (show e ∉ {e | K.EdgeOn (Function.support m) e} from h)]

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
    X.Accepted (Function.support m) R ⥤ X.ConnectedInteractions (K.multiplicitySelection R m) :=
  FullSubgroupoid.incl _ _ ⋙ IndexedFamily.PairProperty.elementsMap
    (P := (X.interactionProperty (K.selectionOn (Function.support m) R)).connected)
    (Q := (X.interactionProperty (K.multiplicitySelection R m)).connected) fun _ _ h =>
      ⟨(X.isInteraction_multiplicitySelection_iff_selectionOn R m _ _).2 h.1, h.2⟩

/-- The reading of `Int_{|m|,R}(X)` among the connected interactions of `σ_R(m, |m|)` is full and
faithful. -/
noncomputable def acceptedToMultiplicityFullyFaithful :
    (X.acceptedToMultiplicity R m).FullyFaithful :=
  (FullSubgroupoid.fullyFaithfulIncl _ _).comp
    (IndexedFamily.PairProperty.elementsMapFullyFaithful _)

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

/-! ## Corollary 5.12 through Lemma 4.8 -/

/-- **Paper I's execution `Int_σ̄(X)` of `σ_R(m, |m|)` with its marks in `ℕ` is `Int_{|m|,R}(X)`**,
under (C2), by an equivalence of groupoids: its `σ̄` is that of the selection `(|m|, R)`
(`truncMarks_natMultiplicitySelection`), whose `Int_σ̄(X)` is `Int_{|m|,R}(X)`
(`executionEquivAccepted`). -/
noncomputable def natMultiplicityExecutionEquivAccepted (h2 : K.Natural) :
    X.Execution h2 (K.natMultiplicitySelection R m).truncMarks ≌
      X.Accepted (Function.support m) R :=
  (X.executionCastEquiv h2 (truncMarks_natMultiplicitySelection (K := K) R m)).trans
    (X.executionEquivAccepted h2 (Function.support m) R)

omit [CharZero k] in
/-- **The sum of Corollary 5.12 is that of Lemma 4.8(5)** for `σ_R(m, |m|)` with its marks in `ℕ`,
under (C2) and (U), along `natMultiplicityExecutionEquivAccepted`: the weight `c_m(Γ) w(Γ)` of an
accepted interaction is `(∏_{λ ∈ N} m(λ)) w(Γ)`, since its links lie on `|m|`, where the marks of
`σ_R(m, |m|)` are the factors of `c_m`; and in both the value is the class of the residual. No
finiteness is asked. -/
theorem series_multiplicityInteractionGroupoid_eq_markedExecution (h2 : K.Natural)
    (hU : K.Unitary) :
    (X.multiplicityInteractionGroupoid R m h2 hU).series =
      (X.markedExecution h2 hU (K.natMultiplicitySelection R m)).series := by
  classical
  refine ValuedGroupoid.series_eq_of_fullyFaithful
    (X := X.markedExecution h2 hU (K.natMultiplicitySelection R m))
    (X' := (X.multiplicityInteractionGroupoid R m h2 hU).toValued)
    (G := (X.natMultiplicityExecutionEquivAccepted R m h2).functor)
    ⟨fun a => ?_, fun _ => rfl, fun a => ?_⟩
    (X.natMultiplicityExecutionEquivAccepted R m h2).fullyFaithfulFunctor
  · have hN : ∀ P ∈ X.famPairs a.1.obj a.1.val.pairs,
        K.EdgeOn (Function.support m) (P.map (X.famTyp a.1.obj)) :=
      ((X.isInteraction_selectionOn_iff _ R _ _).1
        ((X.natMultiplicityExecutionEquivAccepted R m h2).functor.obj a).1.val.2.1).2.2
    have hc : ∏ P ∈ a.1.val.pairs,
          ((K.natMultiplicitySelection R m).marks (X.familyGroupoid.posEdge a.1.obj P) : k) =
        (X.famLinkFactor R m a.1.obj (X.famPairs a.1.obj a.1.val.pairs) : k) := by
      change ∏ P ∈ a.1.val.pairs, (Selection.castMarks k (K.natMultiplicitySelection R m)).marks
        (X.familyGroupoid.posEdge a.1.obj P) = _
      rw [castMarks_natMultiplicitySelection,
        ← famMarks_famPairs (X := X) (K.multiplicitySelection R m).marks a.1.val.pairs,
        X.famMarks_multiplicitySelection R m a.1.obj, ite_eq_left hN]
    rw [markedExecution_weight, hc]
    rfl
  · exact congrArg K.classOf (famResidual_famPairs (X := X) a.1.val.pairs)

/-- **Corollary 5.12 through Lemma 4.8(5)** (ALG-051), as the paper derives it: under (C2) and
(U), for `X` with finite hom-sets, degrees at least `1` and finitely many classes in each degree,
over a field of characteristic `0`, the sum of Corollary 5.12 over the classes of `Int_{|m|,R}(X)`
is `μ(Int_σ(X))` for `σ = σ_R(m, |m|)` with its marks in `ℕ`. -/
theorem series_multiplicityInteractionGroupoid_eq_executionGroupoid
    [∀ y y' : Y, Finite (y ⟶ y')] (h2 : K.Natural) (hU : K.Unitary) (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) :
    (X.multiplicityInteractionGroupoid R m h2 hU).series =
      (X.executionGroupoid h2 hU (K.natMultiplicitySelection R m)).series := by
  rw [X.series_multiplicityInteractionGroupoid_eq_markedExecution R m h2 hU,
    series_executionGroupoid_eq_markedExecution (X := X) h2 hU _ hn hX]

/-- **Lemma 4.8(3) for `E_{m,R}`** (ALG-032, ALG-051): under (C1)–(C4) and (U), for `X` with
finite hom-sets, degrees at least `1` and finitely many classes in each degree, over a field of
characteristic `0`, `log E_{m,R}[e^{μ(X)}] = μ(Int_σ(X))` for `σ = σ_R(m, |m|)` with its marks in
`ℕ`, since `E_{m,R} = E_σ` (Definition 5.4(4), ALG-045). -/
theorem algebraMultiplicityExecution_eq_series_executionGroupoid [∀ y y' : Y, Finite (y ⟶ y')]
    (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) (hU : K.Unitary)
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    K.algebraMultiplicityExecution R m X.series =
      (X.executionGroupoid h2 hU (K.natMultiplicitySelection R m)).series := by
  rw [series_executionGroupoid (X := X) h1 h2 h3 h4 hU _ hn hX, castMarks_natMultiplicitySelection,
    algebraMultiplicityExecution, algebraMultiplicityExpectation_eq_algebraSelectionExpectation]

/-- **Corollary 5.12 by the paper's route** (ALG-051): the statement of
`series_multiplicityInteractionGroupoid`, with the same hypotheses, through `μ(Int_σ(X))` for
`σ = σ_R(m, |m|)` with its marks in `ℕ`: Lemma 4.8(5)
(`series_multiplicityInteractionGroupoid_eq_executionGroupoid`) and then Lemma 4.8(3)
(`algebraMultiplicityExecution_eq_series_executionGroupoid`). -/
theorem series_multiplicityInteractionGroupoid_eq_algebraMultiplicityExecution (h1 : K.TypesKept)
    (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) (hU : K.Unitary)
    [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    (X.multiplicityInteractionGroupoid R m h2 hU).series =
      K.algebraMultiplicityExecution R m X.series :=
  (X.series_multiplicityInteractionGroupoid_eq_executionGroupoid R m h2 hU hn hX).trans
    (X.algebraMultiplicityExecution_eq_series_executionGroupoid R m h1 h2 h3 h4 hU hn hX).symm

end GroupoidOver

end LinearContractionSystem

end Contraction
