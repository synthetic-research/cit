import TranscendentalSyntaxMathlib.ContractionSystems.InteractionComponents

/-!
# The contraction correspondence

Paper II (Algebra) at main 0e8f3800, Theorem 3.15 (ALG-022), *Contraction correspondence*: for a
linear contraction system with (C1)–(C3), a selection `σ = (m, q)` with marks in `𝕂`, and a
groupoid `X` over `R_k` with finite hom-sets, weights in `𝕂`, degrees at least `1` and finitely many
classes in each degree,
`log cp_q e^{D_m} e^{μ(X)} = ∑_{[Γ]} m(N) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`, summed over the classes of
the connected interactions `Γ = (F, N)` of `X` complete for `q` whose pairs have nonzero marks.

* `algebraSelectionExpectation_toClassAlgebra`: under (C2), `E_σ = cp_q e^{D_m}` on `Λ(𝕂)` is
  induced by `E_σ` on formal combinations of configurations.
* `sum_matchings_placedConf`: the step *Matchings and projection* of the proof: for the placed
  configuration `C_F` of a family, the matchings of `C_F` complete for `q` with nonzero marks are
  the images of the interaction matchings of `F`.
* `coefficientwise_seriesExp_series`: the steps *Copies*, *Matchings and projection* and *Orbits*:
  `cp_q e^{D_m} e^{μ(X)}` is the series of all the interactions complete for `q` with nonzero marks,
  connected or not.
* `seriesLog_coefficientwise_seriesExp`: **Theorem 3.15** for marks in `𝕂`, with the step
  *Components* (`algebraSeries_interactionsValued`); the sum is finite in each degree by
  `finiteInEachDegree_pairsValued`.
* `seriesLog_coefficientwise_algebraExpectation`: the form for `cp_{B,R} e^{D_B}`, with
  `isInteraction_selectionOn_iff` and `connectedValued_selectionOn_weight`: the connected
  interactions on `B` complete for `R ∩ 𝕋_B`, each with `m(N) = 1`.
* `famValue_of_staged`: under (C4), `val(Γ) = [C_F/N]`, the class of the global contraction;
  `famValue_of_unitary`: under (C4) and (U), `val(Γ)` is `0` or the class of one configuration, the
  residual `C_F/N`.

The package declarations used are `seriesExp`, `seriesLog` and `seriesLog_seriesExp`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`), `ValuedGroupoid` with `term`, `series`,
`coeff_series` and `FiniteInEachDegree` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`),
`ValuedGroupoid.algebraSeries`, `constantCoeff_algebraSeries` and `coeff_algebraSeries_elements`
(`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`), `IndexedFamily`,
`ValuedGroupoid.indexedFamilies`, `ValuedGroupoid.FiniteInEachDegree.indexedFamilies` and
`ValuedGroupoid.seriesExp_series_indexedFamilies`
(`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`), `Orbits`, `toOrbits` and
`descend_toOrbits` (`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`), `Classes`,
`classOf`, `ClassAlgebra`, `toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`), `toAlgebraEnd`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`),
`MultiplicityOperators.coefficientwise` and `MultiplicityOperators.coeff_coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`), `algebraExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`), `typesOn` and
`EdgeOn` (`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`), `Selection`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`),
`selectionExpectation`, `selectionExpectation_equivariant`, `classSelectionExpectation`,
`algebraSelectionExpectation`, `selectionOn` and `algebraExpectation_eq_algebraSelectionExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectionLaw.lean`), `averagedValue`, `matchings`,
`mem_matchings`, `markProd`, `CompleteFor`, `selectionExpectation_single` and
`averagedValue_of_staged` (`TranscendentalSyntaxMathlib/ContractionSystems/AveragedValues.lean`),
`GroupoidOver` with `toValued`, `series` and `FiniteInEachDegree`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`),
`GroupoidOver.FamPos`, `famTyp`, `placedPos`, `IsPlacement`, `placedConf`,
`mem_positions_placedConf`, `classOf_placedConf`,
`IsFamMatching`, `isFamMatching_iff`, `famMarks`, `famMarksOver`, `famMarks_eq`, `FamComplete`,
`famComplete_iff`, `placement`, `isPlacement_placement` and `famValue`
(`TranscendentalSyntaxMathlib/ContractionSystems/PlacedFamilies.lean`),
`GroupoidOver.IsInteraction`, `interactionProperty`, `ConnectedInteractions`, `pairsValued_weight`,
`interactionsValued`, `connectedValued` and `one_le_connectedValued_degree`
(`TranscendentalSyntaxMathlib/ContractionSystems/Interactions.lean`),
`GroupoidOver.algebraSeries_interactionsValued`
(`TranscendentalSyntaxMathlib/ContractionSystems/InteractionComponents.lean`), and
`exists_sym2Map_eq`, `IndexedFamily.MarkedPairs` and `IndexedFamily.PairProperty.pairSets`
(`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`). No core declaration is used.
-/

namespace Contraction

open Finset CategoryTheory PowerSeries MultiplicityOperators

universe u v

/-- A set of pairs of points of the image of an injective map is the image of a set of pairs. -/
theorem exists_image_sym2Map_eq {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {N' : Finset (Sym2 β)} (h : ∀ P ∈ N', ∀ b ∈ P, ∃ a, f a = b) :
    ∃ N : Finset (Sym2 α), N.image (Sym2.map f) = N' := by
  classical
  refine ⟨N'.preimage (Sym2.map f) (Sym2.map.injective hf).injOn, ?_⟩
  rw [Finset.image_preimage]
  exact Finset.filter_true_of_mem fun P hP => exists_sym2Map_eq (h P hP)

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- Under (C2), `E_σ = cp_q e^{D_m}` on `Λ(𝕂)` is induced by `E_σ` on formal combinations of
configurations. -/
theorem algebraSelectionExpectation_toClassAlgebra (h2 : K.Natural) (σ : Selection k Ty)
    (w : Conf →₀ k) :
    K.algebraSelectionExpectation σ (K.toClassAlgebra w) =
      K.toClassAlgebra (K.selectionExpectation σ w) := by
  change MonoidAlgebra.ofCoeff (M := K.Classes) (K.classSelectionExpectation σ (toOrbits w)) =
    MonoidAlgebra.ofCoeff (M := K.Classes)
      (toOrbits (G := Equiv.Perm Pos) (K.selectionExpectation σ w))
  rw [classSelectionExpectation, descend_toOrbits (K.selectionExpectation_equivariant h2 σ)]

namespace GroupoidOver

variable {K} {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

/-! ## Copies, matchings and orbits -/

section Orbits

variable [Infinite Pos]

/-- **Matchings and projection** (the proof of Theorem 3.15, ALG-022): for the placed configuration
`C_F` of a family, the sum of `m(N) val(C_F, N)` over the matchings `N` of `C_F` complete for `q`
is the sum of `m(N) val(F, N)` over the interaction matchings of `F`: the matchings with a zero mark
contribute `0`, and the others are the images of the interaction matchings. -/
theorem sum_matchings_placedConf (σ : Selection k Ty) (F : IndexedFamily Y)
    [DecidablePred (K.CompleteFor σ.required (X.placedConf F (X.placement F)))] :
    ∑ N ∈ K.matchings (X.placedConf F (X.placement F)) with
        K.CompleteFor σ.required (X.placedConf F (X.placement F)) N,
      K.markProd σ.marks (X.placedConf F (X.placement F)) N •
        K.averagedValue (X.placedConf F (X.placement F)) N =
      ∑ N : (X.interactionProperty σ).pairSets.obj F,
        X.famMarks σ.marks F N.1.pairs • X.famValue F N.1.pairs := by
  classical
  have hπ := X.isPlacement_placement F
  have hfilter := Finset.sum_filter_of_ne
    (s := (K.matchings (X.placedConf F (X.placement F))).filter
      (K.CompleteFor σ.required (X.placedConf F (X.placement F))))
    (f := fun N => K.markProd σ.marks (X.placedConf F (X.placement F)) N •
      K.averagedValue (X.placedConf F (X.placement F)) N)
    (p := fun N => K.markProd σ.marks (X.placedConf F (X.placement F)) N ≠ 0)
    fun N _ hN h0 => hN (by simp only [h0, zero_smul])
  rw [← hfilter]
  symm
  refine Finset.sum_bij (fun N _ => N.1.pairs.image (Sym2.map (X.placedPos F (X.placement F))))
    (fun N _ => ?_) (fun N _ N' _ h => ?_) (fun N' hN' => ?_) (fun N _ => ?_)
  · obtain ⟨hm, hc, hmk⟩ := N.2
    rw [Finset.mem_filter, Finset.mem_filter, mem_matchings]
    exact ⟨⟨(isFamMatching_iff hπ).1 hm, (famComplete_iff σ.required hπ N.1.pairs).1 hc⟩,
      by rwa [← famMarks_eq σ.marks hπ]⟩
  · exact Subtype.ext (IndexedFamily.MarkedPairs.ext
      (Finset.image_injective (Sym2.map.injective hπ) h) (funext fun _ => rfl))
  · rw [Finset.mem_filter, Finset.mem_filter, mem_matchings] at hN'
    obtain ⟨⟨hm, hc⟩, hmk⟩ := hN'
    obtain ⟨N, rfl⟩ := exists_image_sym2Map_eq hπ fun P hP p hp =>
      (mem_positions_placedConf hπ).1 ((hm.1 P hP).2.1 p hp)
    exact ⟨⟨⟨N, fun _ => ()⟩, (isFamMatching_iff hπ).2 hm, (famComplete_iff σ.required hπ N).2 hc,
      by rwa [famMarks_eq σ.marks hπ]⟩, Finset.mem_univ _, rfl⟩
  · rw [famMarks_eq σ.marks hπ]
    rfl

/-- **Copies, matchings and projection** for one family (the proof of Theorem 3.15, ALG-022):
`E_σ` sends the term `w(F)/|Aut F| [C_F]` of a family to `(1/|Aut F|) ∑_N m(N) w(F) val(F, N)`,
over the interaction matchings `N` of `F`. -/
theorem algebraSelectionExpectation_term (h1 : K.TypesKept) (h2 : K.Natural) (σ : Selection k Ty)
    (F : IndexedFamily Y) :
    K.algebraSelectionExpectation σ (X.toValued.indexedFamilies.term F) =
      (Nat.card (F ⟶ F) : k)⁻¹ • ∑ N : (X.interactionProperty σ).pairSets.obj F,
        (X.interactionsValued h1 h2 σ).weight
            ((X.interactionProperty σ).pairSets.elementsMk F N) •
          (X.interactionsValued h1 h2 σ).value
            ((X.interactionProperty σ).pairSets.elementsMk F N) := by
  classical
  have hπ := X.isPlacement_placement F
  have hterm : X.toValued.indexedFamilies.term F =
      ((∏ v, X.weight (F.member v)) / Nat.card (F ⟶ F)) •
        K.toClassAlgebra (Finsupp.single (X.placedConf F (X.placement F)) 1) := by
    rw [ValuedGroupoid.term, toClassAlgebra_single, MonoidAlgebra.smul_single', mul_one,
      classOf_placedConf hπ]
    rfl
  have hE : K.algebraSelectionExpectation σ
      (K.toClassAlgebra (Finsupp.single (X.placedConf F (X.placement F)) 1)) =
        ∑ N : (X.interactionProperty σ).pairSets.obj F,
          X.famMarks σ.marks F N.1.pairs • X.famValue F N.1.pairs := by
    rw [K.algebraSelectionExpectation_toClassAlgebra h2, K.selectionExpectation_single h1, map_sum,
      ← X.sum_matchings_placedConf σ F]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [map_smul]
    rfl
  rw [hterm, map_smul, hE, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  change ((∏ v, X.weight (F.member v)) / Nat.card (F ⟶ F)) •
      (X.famMarks σ.marks F N.1.pairs • X.famValue F N.1.pairs) =
    (Nat.card (F ⟶ F) : k)⁻¹ •
      ((X.famMarks σ.marks F N.1.pairs * ∏ v, X.weight (F.member v)) • X.famValue F N.1.pairs)
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- **Copies, matchings and orbits** (the proof of Theorem 3.15, ALG-022): under (C1) and (C2), for
`X` with finite hom-sets, degrees at least `1` and finitely many classes in each degree,
`cp_q e^{D_m} e^{μ(X)} = ∑_{[Γ]} m(N) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`, over the classes of all the
interactions complete for `q` with nonzero marks, connected or not, the empty one included. -/
theorem coefficientwise_seriesExp_series [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (σ : Selection k Ty) [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) :
    coefficientwise (K.algebraSelectionExpectation σ) (seriesExp X.series) =
      (X.interactionsValued h1 h2 σ).algebraSeries := by
  rw [GroupoidOver.series, ValuedGroupoid.seriesExp_series_indexedFamilies X.toValued hn hX]
  refine PowerSeries.ext fun d => ?_
  have hT := ValuedGroupoid.FiniteInEachDegree.indexedFamilies X.toValued hn hX d
  rw [coeff_coefficientwise, ValuedGroupoid.coeff_series,
    coeff_algebraSeries_elements (X.interactionsValued h1 h2 σ) X.toValued.indexedFamilies.degree
      (fun f => X.toValued.indexedFamilies.degree_eq_of_hom f) (fun _ => rfl) d hT,
    finsum_mem_eq_finite_toFinset_sum _ hT, finsum_mem_eq_finite_toFinset_sum _ hT, map_sum]
  exact Finset.sum_congr rfl fun (κ : IsoClasses (IndexedFamily Y)) _ =>
    X.algebraSelectionExpectation_term h1 h2 σ κ.out

end Orbits

/-! ## The selections of sets of symbols -/

/-- The interactions of the selection `(B, R)` are the matchings on `B` complete for `R ∩ 𝕋_B`. -/
theorem isInteraction_selectionOn_iff (B : Set Sym) (R : Set Ty) (F : IndexedFamily Y)
    (N : Finset (Sym2 (X.FamPos F))) :
    X.IsInteraction (K.selectionOn B R) F N ↔
      X.IsFamMatching F N ∧ X.FamComplete (R ∩ K.typesOn B) F N ∧
        ∀ P ∈ N, K.EdgeOn B (P.map (X.famTyp F)) := by
  have hm : ∀ e, {e | K.EdgeOn B e}.indicator (1 : Sym2 Ty → k) e ≠ 0 ↔ K.EdgeOn B e :=
    fun e => by
      by_cases he : K.EdgeOn B e
      · rw [Set.indicator_of_mem (show e ∈ {e | K.EdgeOn B e} from he)]
        exact ⟨fun _ => he, fun _ => one_ne_zero⟩
      · rw [Set.indicator_of_notMem (show e ∉ {e | K.EdgeOn B e} from he)]
        exact ⟨fun h => absurd rfl h, fun h => absurd h he⟩
  rw [IsInteraction, famMarks, famMarksOver, selectionOn_marks, selectionOn_required,
    Finset.prod_ne_zero_iff]
  simp only [hm]

/-- The interactions of the selection `(B, R)` have the marks `m(N) = 1`. -/
theorem famMarks_selectionOn {B : Set Sym} {R : Set Ty} {F : IndexedFamily Y}
    {N : Finset (Sym2 (X.FamPos F))} (hN : ∀ P ∈ N, K.EdgeOn B (P.map (X.famTyp F))) :
    X.famMarks (K.selectionOn B R).marks F N = 1 :=
  Finset.prod_eq_one fun P hP => Set.indicator_of_mem (hN P hP) _

/-! ## The correspondence -/

section Correspondence

variable [Infinite Pos] [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)

/-- **Theorem 3.15** (ALG-022), *Contraction correspondence*, for marks in `𝕂`: in a linear
contraction system with (C1)–(C3), for a selection `σ = (m, q)` and a groupoid `X` over `R_k` with
finite hom-sets, degrees at least `1` and finitely many classes in each degree,
`log cp_q e^{D_m} e^{μ(X)} = ∑_{[Γ]} m(N) w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ)`, summed over the classes of
the connected interactions `Γ = (F, N)` complete for `q` whose pairs have nonzero marks. -/
theorem seriesLog_coefficientwise_seriesExp (h3 : K.Local) (σ : Selection k Ty)
    [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    seriesLog (coefficientwise (K.algebraSelectionExpectation σ) (seriesExp X.series)) =
      (X.connectedValued h1 h2 σ).algebraSeries := by
  rw [X.coefficientwise_seriesExp_series h1 h2 σ hn hX,
    algebraSeries_interactionsValued h1 h2 σ h3 hn hX,
    seriesLog_seriesExp ((X.connectedValued h1 h2 σ).constantCoeff_algebraSeries
      (one_le_connectedValued_degree h1 h2 σ hn))]

omit [CharZero k] in
/-- The connected interactions of the selection `(B, R)` have the weight `w(F)`. -/
theorem connectedValued_selectionOn_weight (B : Set Sym) (R : Set Ty)
    (e : X.ConnectedInteractions (K.selectionOn B R)) :
    (X.connectedValued h1 h2 (K.selectionOn B R)).weight e = ∏ v, X.weight (e.obj.member v) := by
  rw [pairsValued_weight h1 h2 _ (X.interactionProperty (K.selectionOn B R)).connected
    fun h => h.1.1, X.famMarks_selectionOn
    ((X.isInteraction_selectionOn_iff B R e.obj e.val.1.pairs).1 e.val.2.1).2.2, one_mul]

/-- **Theorem 3.15 for `cp_{B,R} e^{D_B}`** (ALG-022): under (C1)–(C3),
`log cp_{B,R} e^{D_B} e^{μ(X)}` is the series of the connected interactions on `B` complete for `R`
(for `R ∩ 𝕋_B`, `isInteraction_selectionOn_iff`), each with `m(N) = 1`
(`connectedValued_selectionOn_weight`). -/
theorem seriesLog_coefficientwise_algebraExpectation (h3 : K.Local) (R : Set Ty) (B : Set Sym)
    [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    seriesLog (coefficientwise (K.algebraExpectation R B) (seriesExp X.series)) =
      (X.connectedValued h1 h2 (K.selectionOn B R)).algebraSeries := by
  rw [K.algebraExpectation_eq_algebraSelectionExpectation R B]
  exact X.seriesLog_coefficientwise_seriesExp h1 h2 h3 _ hn hX

end Correspondence

/-! ## Under (C4) and (U) -/

section Staged

variable [Infinite Pos] [CharZero k]

/-- **Theorem 3.15 under (C4)** (ALG-022): `val(Γ) = [C_F/N]`, the class of the global
contraction. -/
theorem famValue_of_staged (h1 : K.TypesKept) (h4 : K.Staged) {F : IndexedFamily Y}
    {N : Finset (Sym2 (X.FamPos F))} (hN : X.IsFamMatching F N) :
    X.famValue F N = K.toClassAlgebra (K.contract (X.placedConf F (X.placement F))
      (N.image (Sym2.map (X.placedPos F (X.placement F))))) :=
  K.averagedValue_of_staged h1 h4 ((isFamMatching_iff (X.isPlacement_placement F)).1 hN)

/-- **Theorem 3.15 under (C4) and (U)** (ALG-022): `val(Γ)` is `0` or the class of one
configuration, the residual `C_F/N`. -/
theorem famValue_of_unitary (h1 : K.TypesKept) (h4 : K.Staged) (hU : K.Unitary)
    {F : IndexedFamily Y} {N : Finset (Sym2 (X.FamPos F))} (hN : X.IsFamMatching F N) :
    X.famValue F N = 0 ∨ ∃ D, K.contract (X.placedConf F (X.placement F))
      (N.image (Sym2.map (X.placedPos F (X.placement F)))) = Finsupp.single D 1 ∧
        X.famValue F N = MonoidAlgebra.single (K.classOf D) 1 := by
  rw [X.famValue_of_staged h1 h4 hN]
  rcases hU ((isFamMatching_iff (X.isPlacement_placement F)).1 hN) with h | ⟨D, hD⟩
  · left
    rw [h, map_zero]
  · exact Or.inr ⟨D, hD, by rw [hD, toClassAlgebra_single]⟩

end Staged

end GroupoidOver

end LinearContractionSystem

end Contraction
