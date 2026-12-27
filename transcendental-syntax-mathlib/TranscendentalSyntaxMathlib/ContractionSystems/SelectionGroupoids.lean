import TranscendentalSyntaxMathlib.ContractionSystems.Executions

/-!
# The groupoids of a selection over a linear contraction system

Paper II (Algebra) at main 67ceca11, Lemma 4.8 (ALG-032), *Valuation*, for a linear contraction
system that satisfies (C2) and (U), with infinitely many positions: Paper I's groupoids `Fam(X)`,
`E_σ(Y)` and `Int_σ(X)` over `R_k` (Definition "The two groupoids of a selection") for a selection
`σ = (m, q)` with marks in `ℕ`, and the lemma's items (1), (2), (3) and (5). Its item (4) is
`GroupoidOver.series_eq_of_equivalence` (`ConfigurationGroupoid.lean`). The contraction systems of
Paper I are the unitary linear ones (the remark after Definition 3.1, ALG-013), so (U) is no new
condition. The series take `k` of characteristic `0`, Paper II's standing assumption, and
groupoids over `R_k` with finite hom-sets, which Paper II's definition of them asks.

* `MarkedMatching`, `markedMatchings`, `Matchings`, `matchingResidual`, `matchingGroupoid` and
  `finite_hom_matchings`: **the groupoid `E_σ(Y)`** of the triples `(y, N, c)` of an object `y`, a
  solvable matching `N` of `C_y`, complete for `q`, and marks `c(λ) ∈ {1, …, m(λ)}` on its pairs:
  the category of elements of the functor of marked matchings, under (C2), over `R_k` by the
  residual `C_y/N` under (U), with the weight and the degree of `y`.
* `familyGroupoid`, `placedHom` and `finite_hom_familyGroupoid`: **the groupoid `Fam(X)`** of the
  finite families of objects of `X`, the empty family included, over `R_k` by the product `C_F` of
  the configurations of the members placed apart, with the weights multiplied and the degrees
  added.
* `Execution`, `executionGroupoid` and `finite_hom_execution`: **the execution `Int_σ(X)`**, the
  full subgroupoid of `E_σ(Fam(X))` on the families that are nonempty and connected by their
  matchings, over `R_k` by the residual.
* `FiniteInEachDegree.familyGroupoid` and `series_familyGroupoid`: **Lemma 4.8(1)**, *Copies*: for
  `X` with degrees at least `1`, finite in each degree, `Fam(X)` is finite in each degree and
  `μ(Fam(X)) = e^{μ(X)}`; no axiom of contraction is used.
* `FiniteInEachDegree.matchingGroupoid` and `series_matchingGroupoid`: **Lemma 4.8(2)**,
  *Matchings*: `E_σ(Y)` is finite in each degree when `Y` is, and under (C1) and (C4)
  `μ(E_σ(Y)) = E_σ[μ(Y)]`, by the count of the markings (`card_filter_pairs_eq`,
  `sum_markedMatching`) and the expectation of one configuration
  (`toClassAlgebra_selectionExpectation`).
* `FiniteInEachDegree.executionGroupoid` and `series_executionGroupoid`: **Lemma 4.8(3)**,
  *Execution*: `Int_σ(X)` is finite in each degree, and under (C1), (C3) and (C4)
  `μ(Int_σ(X)) = log E_σ[e^{μ(X)}]`, from Theorem 3.15 (ALG-022) for marks in `k`
  (`seriesLog_coefficientwise_seriesExp`) by the count of the markings of the connected
  interactions (`sum_connectedMatchingValued`).
* `Selection.truncMarks`, `markedExecution` and `series_executionGroupoid_eq_markedExecution`:
  **Lemma 4.8(5)**, *Marks*: with `σ̄ = (min(m, 1), q)`,
  `μ(Int_σ(X)) = ∑_{[Γ]} (∏_{λ ∈ N_Γ} m(λ)) w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)` over the classes of
  `Int_σ̄(X)`. The right side is the series of `Int_σ̄(X)` with the weights
  `(∏_{λ ∈ N_Γ} m(λ)) w(Γ)` (`markedExecution_weight`) and the residuals as values
  (`markedExecution_value`). It is finite in each degree (`FiniteInEachDegree.markedExecution`),
  so the sum is finite in each degree.

The marks of a marked matching are a function on all pairs of positions, `0` off `N`. A matching
is *solvable* when its contraction is not `0`; under (U) it then contracts to one configuration,
its residual (`MarkedMatching.contract_eq_single`). The marks of `σ` are in `ℕ`, read in `k`
(`Selection.castMarks`) for the expectation `E_σ`. Positions lie in one infinite type `Pos`, as for
Proposition 3.11 (ALG-019). The families are indexed by finite types in `Type`, which gives a
groupoid equivalent to that of all finite families, with the same classes and automorphism groups.
Paper I's own `E_σ(Y)`, `Fam(X)` and `Int_σ(X)` are formalised for its partial contraction
systems, with weights in `[0, ∞]` and no series (`MarkedMatchings.lean`, `Families.lean`); the
groupoids here are those of the linear systems, kept separate.

The package declarations used are, from `TranscendentalSyntaxMathlib/ContractionSystems/`:
`LinearContractionSystem` with `TypesKept`, `Natural`, `Local`, `Staged`, `Unitary`, `IsMatching`
and `mem_pairSupport`, and `IsMatchingOf` (`ContractionSystem.lean`); `mem_positions_smul`
(`Classes.lean`); `Classes`, `ClassAlgebra`, `classOf`, `classOf_smul`, `toClassAlgebra` and
`toClassAlgebra_single` (`ClassAlgebra.lean`); `Configurations`, `ConfigurationHom` and
`GroupoidOver` with `config`, `toValued`, `FiniteInEachDegree`, `series`, `coeff_series` and
`classOf_config_eq_of_hom` (`ConfigurationGroupoid.lean`); `GroupoidOver.FamPos`, `FamComplete`,
`IsFamMatching`, `famMarks`, `famMarksOver`, `famTyp`, `famValue`, `placedConf`, `placedPos`,
`placement`, `isPlacement_placement`, `mem_positions_placedConf`, `typ_placedConf`,
`classOf_placedConf`, `posMap` and `positionsFunctor`, with `permOf`, `permOf_apply`, `permOf_smul`,
`typ_toEquiv` and `isMatchingOf_image_iff` (`PlacedFamilies.lean`); `CompleteFor`,
`averagedContraction`, `averagedContraction_single_of_staged`, `markProd`, `mem_matchings` and
`selectionExpectation_single` (`AveragedValues.lean`); `edge` (`SelectedContractions.lean`);
`selectionExpectation` and `algebraSelectionExpectation` (`SelectionLaw.lean`);
`algebraSelectionExpectation_toClassAlgebra` and `GroupoidOver.seriesLog_coefficientwise_seriesExp`
(`ContractionCorrespondence.lean`); `GroupoidOver.interactionProperty` and `connectedValued`
(`Interactions.lean`); `residual`, `residual_eq`, `GroupoidOver.famContract`, `famContract_ne_zero`,
`famResidual`, `famValue_eq_single`, `placementPerm`, `placementPerm_apply` and
`placementPerm_smul` (`Executions.lean`); and `coefficientwise` and `coeff_coefficientwise`
(`MultiplicityOperators.lean`). From `TranscendentalSyntaxMathlib/Algebra/`: `Selection` and
`Selection.castMarks` (`Selections.lean`); `seriesExp` and `seriesLog` (`PowerSeries.lean`);
`IsoClasses` and `ValuedGroupoid` with `series` and `series_eq_of_fullyFaithful`
(`GroupoidSeries.lean`); `ValuedGroupoid.algebraSeries`, `coeff_algebraSeries_elements` and
`finiteInEachDegree_elements` (`FibredSeries.lean`); `FullSubgroupoid`, `FullSubgroupoid.incl`,
`ValuedGroupoid.FiniteInEachDegree.restrict`, `ValuedGroupoid.algebraSeries_eq_series` and
`ValuedGroupoid.algebraSeries_restrict` (`FullSubgroupoids.lean`); `IndexedFamily`,
`ValuedGroupoid.indexedFamilies`, `ValuedGroupoid.FiniteInEachDegree.indexedFamilies` and
`ValuedGroupoid.seriesExp_series_indexedFamilies` (`IndexedFamilies.lean`); and
`IndexedFamily.FamConnected`, `famConnected_image`, `posMap_id`, `posMap_comp`, `MarkedPairs`,
`MarkedPairs.ext`, `PairProperty.connected` and `pairSets` (`FamilyComponents.lean`). No core
declaration is used.
-/

namespace Contraction

open Finset CategoryTheory PowerSeries MultiplicityOperators

universe u v

namespace Selection

variable {Ty : Type*}

/-- The selection `σ̄ = (min(m, 1), q)` of a selection `σ = (m, q)` with marks in `ℕ`: its marks
truncated at `1`. -/
def truncMarks (σ : Selection ℕ Ty) : Selection ℕ Ty :=
  ⟨fun e => min (σ.marks e) 1, σ.required⟩

/-- The marks of `σ̄` are those of `σ` truncated at `1`. -/
theorem truncMarks_marks (σ : Selection ℕ Ty) (e : Sym2 Ty) :
    σ.truncMarks.marks e = min (σ.marks e) 1 :=
  rfl

/-- `σ̄` has the required types of `σ`. -/
theorem truncMarks_required (σ : Selection ℕ Ty) : σ.truncMarks.required = σ.required :=
  rfl

end Selection

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] {K : LinearContractionSystem k Sym Ty Pos Conf}

namespace GroupoidOver

variable {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

/-! ## Marked matchings of an object -/

/-- The pair of types of a pair of positions of an object. -/
def posEdge (y : Y) (P : Sym2 (X.positionsFunctor.obj y)) : Sym2 Ty :=
  P.map fun r : X.positionsFunctor.obj y => K.typ (X.config y) r.1

/-- A set of pairs of positions of an object is a *matching* of `C_y`: pairwise disjoint pairs of
two distinct positions with complementary types. -/
def IsPosMatching (y : Y) (N : Finset (Sym2 (X.positionsFunctor.obj y))) : Prop :=
  IsMatchingOf K.Compl Finset.univ (fun r : X.positionsFunctor.obj y => K.typ (X.config y) r.1) N

/-- A set of pairs of positions of an object is *complete* for a set of types `q` when every
position whose type lies in `q` is in one of its pairs. -/
def PosComplete (q : Set Ty) (y : Y) (N : Finset (Sym2 (X.positionsFunctor.obj y))) : Prop :=
  ∀ r : X.positionsFunctor.obj y, K.typ (X.config y) r.1 ∈ q → ∃ P ∈ N, r ∈ P

/-- The pairs of positions of `Pos` that a set of pairs of positions of an object gives. -/
def valPairs (y : Y) (N : Finset (Sym2 (X.positionsFunctor.obj y))) : Finset (Sym2 Pos) :=
  N.image (Sym2.map Subtype.val)

/-- **A marked matching** `(N, c)` of an object `y` for a selection `σ = (m, q)` with marks in `ℕ`
(Paper I, Definition "The two groupoids of a selection"): a solvable matching `N` of `C_y`,
complete for `q`, with marks `c(λ) ∈ {1, …, m(λ)}` on its pairs. The pairs are pairs of positions
of `C_y`, *solvable* reads as a contraction `C_y/N` other than `0`, and the marks are a function on
all pairs of positions, `0` off `N`. -/
@[ext]
structure MarkedMatching (σ : Selection ℕ Ty) (y : Y) where
  /-- The pairs `N`. -/
  pairs : Finset (Sym2 (X.positionsFunctor.obj y))
  /-- The marks `c`, `0` off `N`. -/
  marks : Sym2 (X.positionsFunctor.obj y) → ℕ
  isPosMatching : X.IsPosMatching y pairs
  posComplete : X.PosComplete σ.required y pairs
  solvable : K.contract (X.config y) (X.valPairs y pairs) ≠ 0
  marks_mem : ∀ P ∈ pairs, 1 ≤ marks P ∧ marks P ≤ σ.marks (X.posEdge y P)
  marks_eq_zero : ∀ P ∉ pairs, marks P = 0

variable {X}

section Transport

variable {y y' y'' : Y}

/-- The bijection of positions of a morphism, `p(g)`. -/
abbrev posEquiv (g : y ⟶ y') : X.positionsFunctor.obj y ≃ X.positionsFunctor.obj y' :=
  ConfigurationHom.toEquiv (X.proj.map g)

/-- The identity has the identity bijection of positions. -/
theorem posEquiv_id (y : Y) : X.posEquiv (𝟙 y) = Equiv.refl _ := by
  refine Equiv.ext fun r => ?_
  show ConfigurationHom.toEquiv (X.proj.map (𝟙 y)) r = r
  rw [X.proj.map_id]
  rfl

/-- The bijection of positions of a composite is the composite of the bijections. -/
theorem posEquiv_comp (f : y ⟶ y') (g : y' ⟶ y'') :
    X.posEquiv (f ≫ g) = (X.posEquiv f).trans (X.posEquiv g) := by
  refine Equiv.ext fun r => ?_
  show ConfigurationHom.toEquiv (X.proj.map (f ≫ g)) r =
    ConfigurationHom.toEquiv (X.proj.map g) (ConfigurationHom.toEquiv (X.proj.map f) r)
  rw [X.proj.map_comp]
  rfl

/-- The bijection of positions of a morphism keeps the types. -/
theorem typ_posEquiv (g : y ⟶ y') (r : X.positionsFunctor.obj y) :
    K.typ (X.config y') (X.posEquiv g r) = K.typ (X.config y) r :=
  K.typ_toEquiv (X.proj.map g) r

/-- A morphism keeps the pair of types of a pair of positions. -/
theorem posEdge_map (g : y ⟶ y') (P : Sym2 (X.positionsFunctor.obj y)) :
    X.posEdge y' (Sym2.map (X.posEquiv g) P) = X.posEdge y P := by
  rw [posEdge, posEdge, Sym2.map_map]
  congr 1
  funext r
  exact X.typ_posEquiv g r

/-- A morphism carries matchings to matchings, and back. -/
theorem isPosMatching_image (g : y ⟶ y') {N : Finset (Sym2 (X.positionsFunctor.obj y))} :
    X.IsPosMatching y' (N.image (Sym2.map (X.posEquiv g))) ↔ X.IsPosMatching y N :=
  isMatchingOf_image_iff (X.posEquiv g).injective
    (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) (X.typ_posEquiv g) N

/-- A morphism carries the sets of pairs complete for `q` to sets complete for `q`, and
back. -/
theorem posComplete_image (q : Set Ty) (g : y ⟶ y')
    {N : Finset (Sym2 (X.positionsFunctor.obj y))} :
    X.PosComplete q y' (N.image (Sym2.map (X.posEquiv g))) ↔ X.PosComplete q y N := by
  constructor
  · intro h r hr
    rw [← X.typ_posEquiv g] at hr
    obtain ⟨_, hP', hrP'⟩ := h _ hr
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
    obtain ⟨r', hr', hrr'⟩ := Sym2.mem_map.1 hrP'
    exact ⟨P, hP, (X.posEquiv g).injective hrr' ▸ hr'⟩
  · intro h r' hr'
    obtain ⟨r, rfl⟩ := (X.posEquiv g).surjective r'
    rw [X.typ_posEquiv g] at hr'
    obtain ⟨P, hP, hrP⟩ := h r hr'
    exact ⟨_, mem_image_of_mem _ hP, Sym2.mem_map.2 ⟨r, hrP, rfl⟩⟩

/-- The pairs of positions of `Pos` of a moved set of pairs are those of the set, moved by any
permutation of `Pos` that carries `p(g)`. -/
theorem valPairs_image (g : y ⟶ y') (N : Finset (Sym2 (X.positionsFunctor.obj y))) :
    X.valPairs y' (N.image (Sym2.map (X.posEquiv g))) =
      (X.valPairs y N).image (Sym2.map (K.permOf (X.proj.map g))) := by
  rw [valPairs, valPairs, Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun P _ => ?_
  simp only [Function.comp_apply, Sym2.map_map]
  congr 1
  funext r
  exact (K.permOf_apply (X.proj.map g) r).symm

/-- A set of pairs of positions of `y` is a matching of `C_y` exactly when its pairs in `Pos`
are one. -/
theorem isMatching_valPairs {y : Y} {N : Finset (Sym2 (X.positionsFunctor.obj y))} :
    K.IsMatching (X.config y) (X.valPairs y N) ↔ X.IsPosMatching y N :=
  isMatchingOf_image_iff Subtype.val_injective (fun r => ⟨fun _ => mem_univ r, fun _ => r.2⟩)
    (fun _ => rfl) N

/-- Under (C2), a morphism carries the contraction of a matching to the contraction of its image,
by a permutation of `Pos` that carries it. -/
theorem contract_valPairs_image (h2 : K.Natural) (g : y ⟶ y')
    {N : Finset (Sym2 (X.positionsFunctor.obj y))} (hN : X.IsPosMatching y N) :
    K.contract (X.config y') (X.valPairs y' (N.image (Sym2.map (X.posEquiv g)))) =
      Finsupp.mapDomain (K.permOf (X.proj.map g) • ·)
        (K.contract (X.config y) (X.valPairs y N)) := by
  rw [X.valPairs_image g N, ← h2 _ (isMatching_valPairs.2 hN)]
  congr 1
  exact (K.permOf_smul (X.proj.map g)).symm

end Transport

/-! ## The functor of marked matchings and the groupoid `E_σ(Y)` -/

variable {σ : Selection ℕ Ty} {y y' y'' : Y}

/-- A marked matching moved along a morphism `g`, under (C2): the pairs `p(g) N` and the marks
`c ∘ p(g)⁻¹`. -/
noncomputable def MarkedMatching.map (h2 : K.Natural) (g : y ⟶ y') (s : X.MarkedMatching σ y) :
    X.MarkedMatching σ y' where
  pairs := s.pairs.image (Sym2.map (X.posEquiv g))
  marks P := s.marks (Sym2.map (X.posEquiv g).symm P)
  isPosMatching := (X.isPosMatching_image g).2 s.isPosMatching
  posComplete := (X.posComplete_image σ.required g).2 s.posComplete
  solvable := by
    rw [X.contract_valPairs_image h2 g s.isPosMatching]
    exact fun h => s.solvable ((Finsupp.mapDomain_injective (MulAction.injective _))
      (h.trans Finsupp.mapDomain_zero.symm))
  marks_mem P' hP' := by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
    rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id, X.posEdge_map]
    exact s.marks_mem P hP
  marks_eq_zero P hP := s.marks_eq_zero _ fun h => hP (mem_image.2 ⟨_, h, by
    rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩)

/-- The pairs of a moved marked matching are the moved pairs. -/
theorem MarkedMatching.map_pairs (h2 : K.Natural) (g : y ⟶ y') (s : X.MarkedMatching σ y) :
    (s.map h2 g).pairs = s.pairs.image (Sym2.map (X.posEquiv g)) :=
  rfl

/-- Moving along the identity changes nothing. -/
theorem MarkedMatching.map_id (h2 : K.Natural) (s : X.MarkedMatching σ y) :
    s.map h2 (𝟙 y) = s := by
  refine MarkedMatching.ext ?_ (funext fun P => ?_)
  · rw [map_pairs, posEquiv_id, Equiv.coe_refl, Sym2.map_id, Finset.image_id]
  · show s.marks (Sym2.map (X.posEquiv (𝟙 y)).symm P) = s.marks P
    rw [posEquiv_id, Equiv.refl_symm, Equiv.coe_refl, Sym2.map_id, id]

/-- Moving along a composite is moving along each morphism in turn. -/
theorem MarkedMatching.map_comp (h2 : K.Natural) (f : y ⟶ y') (g : y' ⟶ y'')
    (s : X.MarkedMatching σ y) : s.map h2 (f ≫ g) = (s.map h2 f).map h2 g := by
  refine MarkedMatching.ext ?_ (funext fun P => ?_)
  · rw [map_pairs, map_pairs, map_pairs, Finset.image_image, posEquiv_comp]
    refine Finset.image_congr fun P _ => ?_
    rw [Function.comp_apply, Sym2.map_map]
    rfl
  · show s.marks (Sym2.map (X.posEquiv (f ≫ g)).symm P) =
      s.marks (Sym2.map (X.posEquiv f).symm (Sym2.map (X.posEquiv g).symm P))
    rw [Sym2.map_map, posEquiv_comp, Equiv.symm_trans]
    rfl

variable (X) in
/-- **The marked matchings functor**, under (C2): an object goes to its marked matchings for `σ`,
and a morphism `g` moves them along `p(g)`. -/
noncomputable abbrev markedMatchings (h2 : K.Natural) (σ : Selection ℕ Ty) : Y ⥤ Type _ where
  obj y := X.MarkedMatching σ y
  map g := ↾(MarkedMatching.map h2 g)
  map_id y := ConcreteCategory.hom_ext _ _ fun s => by
    change s.map h2 (𝟙 y) = s
    exact MarkedMatching.map_id h2 s
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => by
    change s.map h2 (f ≫ g) = (s.map h2 f).map h2 g
    exact MarkedMatching.map_comp h2 f g s

/-- The functor of marked matchings moves a marked matching along a morphism. -/
theorem markedMatchings_map (h2 : K.Natural) (g : y ⟶ y') (s : X.MarkedMatching σ y) :
    (X.markedMatchings h2 σ).map g s = s.map h2 g :=
  rfl

/-- The marks of a marked matching are bounded by the largest mark of a pair of positions. -/
theorem MarkedMatching.marks_le (s : X.MarkedMatching σ y) (P : Sym2 (X.positionsFunctor.obj y)) :
    s.marks P ≤ Finset.univ.sup fun Q => σ.marks (X.posEdge y Q) := by
  by_cases hP : P ∈ s.pairs
  · exact (s.marks_mem P hP).2.trans (Finset.le_sup (f := fun Q => σ.marks (X.posEdge y Q))
      (mem_univ P))
  · rw [s.marks_eq_zero P hP]
    exact Nat.zero_le _

/-- An object has finitely many marked matchings. -/
instance (σ : Selection ℕ Ty) (y : Y) : Finite (X.MarkedMatching σ y) :=
  Finite.of_injective
    (fun s : X.MarkedMatching σ y => (s.pairs, fun P =>
      (⟨s.marks P, Nat.lt_succ_of_le (s.marks_le P)⟩ :
        Fin ((Finset.univ.sup fun Q => σ.marks (X.posEdge y Q)) + 1))))
    fun _ _ h => MarkedMatching.ext (congrArg Prod.fst h)
      (funext fun P => congrArg Fin.val (congrFun (congrArg Prod.snd h) P))

/-- The marked matchings of an object, as a finite type. -/
noncomputable instance (σ : Selection ℕ Ty) (y : Y) : Fintype (X.MarkedMatching σ y) :=
  Fintype.ofFinite _

/-- The values of the functor of marked matchings, as finite types. -/
noncomputable instance (h2 : K.Natural) (σ : Selection ℕ Ty) (y : Y) :
    Fintype ((X.markedMatchings h2 σ).obj y) :=
  inferInstanceAs (Fintype (X.MarkedMatching σ y))

variable (X) in
/-- **The groupoid `E_σ(Y)`** of the triples `(y, N, c)` (Paper I, Definition "The two groupoids
of a selection"), under (C2): the category of elements of the marked matchings functor. A
morphism `(y, N, c) → (y', N', c')` is a morphism `g` of `Y` with `p(g) N = N'` and `c' ∘ p(g) = c`.
-/
abbrev Matchings (h2 : K.Natural) (σ : Selection ℕ Ty) : Type _ :=
  (X.markedMatchings h2 σ).Elements

variable (X) in
/-- `E_σ(Y)` has finite hom-sets when `Y` has. -/
theorem finite_hom_matchings [∀ y y' : Y, Finite (y ⟶ y')] (h2 : K.Natural) (σ : Selection ℕ Ty)
    (e e' : X.Matchings h2 σ) : Finite (e ⟶ e') :=
  inferInstance

/-- The matching `N` of an element, in `Pos`. -/
abbrev MarkedMatching.valPairs (s : X.MarkedMatching σ y) : Finset (Sym2 Pos) :=
  X.valPairs y s.pairs

/-- The pairs of a marked matching, in `Pos`, are a matching of `C_y`. -/
theorem MarkedMatching.isMatching (s : X.MarkedMatching σ y) :
    K.IsMatching (X.config y) s.valPairs :=
  isMatching_valPairs.2 s.isPosMatching

/-- Under (U), a marked matching contracts to its residual. -/
theorem MarkedMatching.contract_eq_single (hU : K.Unitary) (s : X.MarkedMatching σ y) :
    K.contract (X.config y) s.valPairs =
      Finsupp.single (K.residual (X.config y) s.valPairs) 1 := by
  rcases hU s.isMatching with h0 | ⟨D, hD⟩
  · exact absurd h0 s.solvable
  · rw [residual_eq hD]
    exact hD

/-- Under (U), the residual of a marked matching is the configuration of its contraction. -/
theorem MarkedMatching.residual_mem_support (hU : K.Unitary) (s : X.MarkedMatching σ y) :
    K.residual (X.config y) s.valPairs ∈ (K.contract (X.config y) s.valPairs).support := by
  rw [s.contract_eq_single hU, Finsupp.mem_support_single]
  exact ⟨rfl, one_ne_zero⟩

/-- Under (U), the positions of the residual are positions of `C_y`. -/
theorem MarkedMatching.mem_positions_of_mem_residual (hU : K.Unitary) (s : X.MarkedMatching σ y)
    {p : Pos} (hp : p ∈ K.positions (K.residual (X.config y) s.valPairs)) :
    p ∈ K.positions (X.config y) := by
  rw [K.positions_contract s.isMatching _ (s.residual_mem_support hU), Finset.mem_sdiff] at hp
  exact hp.1

/-- Under (C2) and (U), a morphism carries the residual of a marked matching to the residual of its
image, by a permutation of `Pos` that carries it. -/
theorem MarkedMatching.residual_map (h2 : K.Natural) (hU : K.Unitary) (g : y ⟶ y')
    (s : X.MarkedMatching σ y) :
    K.residual (X.config y') (s.map h2 g).valPairs =
      K.permOf (X.proj.map g) • K.residual (X.config y) s.valPairs := by
  have hc := X.contract_valPairs_image h2 g s.isPosMatching
  rw [s.contract_eq_single hU, Finsupp.mapDomain_single] at hc
  exact residual_eq hc

/-- **The residual of a morphism** of `E_σ(Y)`: the bijection of the positions of the residuals
that a permutation of `Pos` carrying `p(g)` gives, a morphism of `R_k`. -/
noncomputable def MarkedMatching.residualHom (h2 : K.Natural) (hU : K.Unitary) (g : y ⟶ y')
    (s : X.MarkedMatching σ y) {s' : X.MarkedMatching σ y'} (hs : s.map h2 g = s') :
    K.ConfigurationHom ⟨K.residual (X.config y) s.valPairs⟩
      ⟨K.residual (X.config y') s'.valPairs⟩ :=
  ⟨(K.permOf (X.proj.map g)).subtypeEquiv fun p => by
      rw [← hs, s.residual_map h2 hU g]
      exact K.mem_positions_smul.symm,
    K.permOf (X.proj.map g), fun _ => rfl, by rw [← hs, s.residual_map h2 hU g]⟩

/-- The residual of a morphism moves a position as the permutation of `Pos` of `p(g)` does. -/
theorem MarkedMatching.residualHom_apply (h2 : K.Natural) (hU : K.Unitary) (g : y ⟶ y')
    (s : X.MarkedMatching σ y) {s' : X.MarkedMatching σ y'} (hs : s.map h2 g = s')
    (p : K.positions (K.residual (X.config y) s.valPairs)) :
    ((s.residualHom h2 hU g hs).toEquiv p : Pos) = K.permOf (X.proj.map g) p :=
  rfl

/-- A permutation of `Pos` that carries `p(g)` moves a position of the residual as `p(g)` does. -/
theorem MarkedMatching.permOf_residual (hU : K.Unitary) (g : y ⟶ y') (s : X.MarkedMatching σ y)
    {p : Pos} (hp : p ∈ K.positions (K.residual (X.config y) s.valPairs)) :
    K.permOf (X.proj.map g) p =
      (X.posEquiv g ⟨p, s.mem_positions_of_mem_residual hU hp⟩ : Pos) :=
  K.permOf_apply (X.proj.map g) ⟨p, s.mem_positions_of_mem_residual hU hp⟩

variable (X) in
/-- **The residual functor** `res : E_σ(Y) → R_k`, under (C2) and (U): `(y, N, c)` goes to the
residual `C_y/N`, and a morphism to the bijection of the positions of the residuals that it gives,
the restriction of `p(g)`. -/
noncomputable def matchingResidual (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) :
    X.Matchings h2 σ ⥤ K.Configurations where
  obj e := ⟨K.residual (X.config e.obj) e.val.valPairs⟩
  map {e _} g := e.val.residualHom h2 hU g.hom g.map_val
  map_id e := ConfigurationHom.ext (Equiv.ext fun p => Subtype.ext (by
    change K.permOf (X.proj.map (𝟙 e.obj)) p = p
    rw [e.val.permOf_residual hU (𝟙 e.obj) p.2, posEquiv_id]
    rfl))
  map_comp {e e' _} f g := ConfigurationHom.ext (Equiv.ext fun p => Subtype.ext (by
    change K.permOf (X.proj.map (f.hom ≫ g.hom)) p =
      K.permOf (X.proj.map g.hom) (K.permOf (X.proj.map f.hom) p)
    have hp' : K.permOf (X.proj.map f.hom) p ∈
        K.positions (K.residual (X.config e'.obj) e'.val.valPairs) :=
      ((e.val.residualHom h2 hU f.hom f.map_val).toEquiv p).2
    rw [e.val.permOf_residual hU (f.hom ≫ g.hom) p.2, e'.val.permOf_residual hU g.hom hp',
      posEquiv_comp, Equiv.trans_apply]
    apply congrArg Subtype.val
    apply congrArg (X.posEquiv g.hom)
    exact Subtype.ext (e.val.permOf_residual hU f.hom p.2).symm))

variable (X) in
/-- **The groupoid `E_σ(Y)` over `R_k`**, under (C2) and (U): over `R_k` by the residual functor,
with the weight and the degree of `y` at `(y, N, c)`. -/
noncomputable def matchingGroupoid (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) :
    K.GroupoidOver (X.Matchings h2 σ) where
  proj := X.matchingResidual h2 hU σ
  weight e := X.weight e.obj
  degree e := X.degree e.obj
  weight_eq_of_hom g := X.weight_eq_of_hom g.hom
  degree_eq_of_hom g := X.degree_eq_of_hom g.hom

/-! ## Finiteness and the algebra-valued groupoid -/

/-- **Lemma 4.8(2)**, *Matchings*, finiteness: under (C2) and (U), if `Y` is finite in each degree,
so is `E_σ(Y)`. -/
theorem FiniteInEachDegree.matchingGroupoid {X : K.GroupoidOver Y} (hX : X.FiniteInEachDegree)
    (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) :
    (X.matchingGroupoid h2 hU σ).FiniteInEachDegree :=
  finiteInEachDegree_elements (X.matchingGroupoid h2 hU σ).toValued X.degree
    (fun g => X.degree_eq_of_hom g) (fun _ => rfl) hX

/-! ## Counting the marked matchings -/

section Counting

variable {σ : Selection ℕ Ty} {y : Y}

variable (X) in
open Classical in
/-- The *solvable complete matchings* of an object for a set of types `q`: the matchings of `C_y`,
complete for `q`, whose contraction is not `0`; the sets of pairs of its marked matchings. -/
noncomputable def solvableMatchings (q : Set Ty) (y : Y) :
    Finset (Finset (Sym2 (X.positionsFunctor.obj y))) :=
  Finset.univ.filter fun N =>
    X.IsPosMatching y N ∧ X.PosComplete q y N ∧ K.contract (X.config y) (X.valPairs y N) ≠ 0

/-- The solvable complete matchings for `q` are the matchings of `C_y`, complete for `q`,
whose contraction is not `0`. -/
theorem mem_solvableMatchings {q : Set Ty} {N : Finset (Sym2 (X.positionsFunctor.obj y))} :
    N ∈ X.solvableMatchings q y ↔
      X.IsPosMatching y N ∧ X.PosComplete q y N ∧ K.contract (X.config y) (X.valPairs y N) ≠ 0 := by
  classical
  rw [solvableMatchings, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ N)

/-- The pairs of a marked matching are a solvable complete matching. -/
theorem MarkedMatching.pairs_mem_solvableMatchings (s : X.MarkedMatching σ y) :
    s.pairs ∈ X.solvableMatchings σ.required y :=
  mem_solvableMatchings.2 ⟨s.isPosMatching, s.posComplete, s.solvable⟩

/-- A solvable complete matching `N` has `∏_{λ ∈ N} m(λ)` markings: the marked matchings on it. -/
theorem card_filter_pairs_eq {N : Finset (Sym2 (X.positionsFunctor.obj y))}
    (hN : N ∈ X.solvableMatchings σ.required y) :
    (Finset.univ.filter fun s : X.MarkedMatching σ y => s.pairs = N).card =
      ∏ P ∈ N, σ.marks (X.posEdge y P) := by
  classical
  obtain ⟨hm, hc, hs⟩ := mem_solvableMatchings.1 hN
  have hcard : (N.pi fun P => Finset.Icc 1 (σ.marks (X.posEdge y P))).card =
      ∏ P ∈ N, σ.marks (X.posEdge y P) := by
    rw [Finset.card_pi]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard]
  refine Finset.card_bij' (fun s _ P _ => s.marks P)
    (fun c hc' => ⟨N, fun P => if h : P ∈ N then c P h else 0, hm, hc, hs, fun P hP => by
        rw [dite_eq_left hP]
        exact Finset.mem_Icc.1 (Finset.mem_pi.1 hc' P hP),
      fun P hP => by rw [dite_eq_right hP]⟩) (fun s hs' => ?_) (fun c _ => ?_) (fun s hs' => ?_)
    (fun c _ => ?_)
  · have hsN := (Finset.mem_filter.1 hs').2
    refine Finset.mem_pi.2 fun P hP => Finset.mem_Icc.2 ?_
    exact s.marks_mem P (hsN ▸ hP)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  · have hsN := (Finset.mem_filter.1 hs').2
    refine MarkedMatching.ext hsN.symm (funext fun P => ?_)
    show (if h : P ∈ N then s.marks P else 0) = s.marks P
    by_cases hP : P ∈ N
    · rw [dite_eq_left hP]
    · rw [dite_eq_right hP, s.marks_eq_zero P (hsN ▸ hP)]
  · funext P hP
    show (if h : P ∈ N then c P h else 0) = c P hP
    rw [dite_eq_left hP]

/-- **The count of the marked matchings**: a sum over the marked matchings of an object of a
function of their pairs counts each solvable complete matching `N` with its `∏_{λ ∈ N} m(λ)`
markings. -/
theorem sum_markedMatching {M : Type*} [AddCommMonoid M] (σ : Selection ℕ Ty) (y : Y)
    (g : Finset (Sym2 (X.positionsFunctor.obj y)) → M) :
    ∑ s : X.MarkedMatching σ y, g s.pairs =
      ∑ N ∈ X.solvableMatchings σ.required y, (∏ P ∈ N, σ.marks (X.posEdge y P)) • g N := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : X.MarkedMatching σ y => s.pairs)
    (t := X.solvableMatchings σ.required y) fun s _ => s.pairs_mem_solvableMatchings]
  refine Finset.sum_congr rfl fun N hN => ?_
  rw [Finset.sum_congr rfl fun s hs => congrArg g (Finset.mem_filter.1 hs).2, Finset.sum_const,
    card_filter_pairs_eq hN]

/-- Every matching of `C_y` is the matching of `Pos` of a set of pairs of positions of `y`. -/
theorem exists_valPairs_eq {N : Finset (Sym2 Pos)} (hN : K.IsMatching (X.config y) N) :
    ∃ N₀ : Finset (Sym2 (X.positionsFunctor.obj y)), X.valPairs y N₀ = N := by
  classical
  refine ⟨Finset.univ.filter fun P₀ => Sym2.map Subtype.val P₀ ∈ N, Finset.ext fun P => ?_⟩
  rw [valPairs, Finset.mem_image]
  constructor
  · rintro ⟨P₀, hP₀, rfl⟩
    exact (Finset.mem_filter.1 hP₀).2
  · intro hP
    have hpos : ∀ p ∈ P, p ∈ K.positions (X.config y) := (hN.1 P hP).2.1
    revert hP hpos
    refine Sym2.ind (fun a b => ?_) P
    intro hP hpos
    refine ⟨s(⟨a, hpos a (Sym2.mem_mk_left a b)⟩, ⟨b, hpos b (Sym2.mem_mk_right a b)⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Sym2.map_mk]
      exact hP
    · rw [Sym2.map_mk]

/-- A set of pairs of positions of `y` is complete for `q` exactly when its pairs in `Pos`
are complete for `q` in `C_y`. -/
theorem posComplete_iff_completeFor {q : Set Ty} {N : Finset (Sym2 (X.positionsFunctor.obj y))} :
    X.PosComplete q y N ↔ K.CompleteFor q (X.config y) (X.valPairs y N) := by
  constructor
  · intro h p hp hq
    obtain ⟨P₀, hP₀, hr⟩ := h ⟨p, hp⟩ hq
    exact mem_pairSupport.2 ⟨_, Finset.mem_image_of_mem _ hP₀, Sym2.mem_map.2 ⟨_, hr, rfl⟩⟩
  · intro h r hq
    obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 (h r.1 r.2 hq)
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨r', hr', hrr'⟩ := Sym2.mem_map.1 hpP
    exact ⟨P₀, hP₀, (Subtype.ext hrr' : r' = r) ▸ hr'⟩

/-- The pair of types in `C_y` of a pair of positions of `y`, read in `Pos`, is its pair of
types. -/
theorem edge_valPairs (P : Sym2 (X.positionsFunctor.obj y)) :
    K.edge (X.config y) (Sym2.map Subtype.val P) = X.posEdge y P := by
  rw [edge, posEdge, Sym2.map_map]
  rfl

variable (X) in
/-- The product `∏_{λ ∈ N} m(λ)` of marks in `ℕ` over a set of pairs of positions of an object,
in the field. -/
def markCount (m : Sym2 Ty → ℕ) (y : Y) (N : Finset (Sym2 (X.positionsFunctor.obj y))) : k :=
  ∏ P ∈ N, (m (X.posEdge y P) : k)

/-- A morphism keeps the product of the marks of a set of pairs. -/
theorem markCount_image (m : Sym2 Ty → ℕ) {y y' : Y} (g : y ⟶ y')
    (N : Finset (Sym2 (X.positionsFunctor.obj y))) :
    X.markCount m y' (N.image (Sym2.map (X.posEquiv g))) = X.markCount m y N := by
  rw [markCount, markCount,
    Finset.prod_image fun P _ Q _ h => Sym2.map.injective (X.posEquiv g).injective h]
  exact Finset.prod_congr rfl fun P _ => by rw [posEdge_map]

/-- With every mark `1`, the product of the marks is `1`. -/
theorem markCount_one (y : Y) (N : Finset (Sym2 (X.positionsFunctor.obj y))) :
    X.markCount (fun _ => 1) y N = 1 := by
  rw [markCount, Nat.cast_one, Finset.prod_const_one]

end Counting

variable [Infinite Pos]

variable (X) in
/-- The valued groupoid of a groupoid over `R_k` with values in the algebra `Λ(𝕂)`: the class
`[C_y]` as a basis element. -/
noncomputable def algebraValued : ValuedGroupoid k K.ClassAlgebra Y where
  weight := X.weight
  degree := X.degree
  value y := MonoidAlgebra.single (K.classOf (X.config y)) 1
  weight_eq_of_hom := X.weight_eq_of_hom
  degree_eq_of_hom := X.degree_eq_of_hom
  value_eq_of_hom f := by rw [X.classOf_config_eq_of_hom f]

/-- The series of the algebra-valued groupoid is the series `μ(Y)`. -/
theorem algebraSeries_algebraValued : X.algebraValued.algebraSeries = X.series :=
  ValuedGroupoid.algebraSeries_eq_series (X := X.toValued) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl

/-! ## The series of `E_σ(Y)` -/

section MatchingSeries

variable [CharZero k]

/-- Under (C1), (C4) and (U), the expectation of the configuration of an object sums the classes
of the residuals of its solvable complete matchings, each counted with its number of markings:
`E_σ[C_y] = ∑_{(N, c)} C_y/N`. -/
theorem toClassAlgebra_selectionExpectation (h1 : K.TypesKept) (h4 : K.Staged) (hU : K.Unitary)
    (σ : Selection ℕ Ty) (y : Y) :
    K.toClassAlgebra (K.selectionExpectation (Selection.castMarks k σ)
        (Finsupp.single (X.config y) 1)) =
      ∑ N ∈ X.solvableMatchings σ.required y,
        ((∏ P ∈ N, σ.marks (X.posEdge y P) : ℕ) : k) •
          MonoidAlgebra.single (K.classOf (K.residual (X.config y) (X.valPairs y N))) 1 := by
  classical
  have hfg : ∀ N₀ ∈ X.solvableMatchings σ.required y,
      ((∏ P ∈ N₀, σ.marks (X.posEdge y P) : ℕ) : k) •
          MonoidAlgebra.single (K.classOf (K.residual (X.config y) (X.valPairs y N₀))) 1 =
        K.toClassAlgebra (K.markProd (Selection.castMarks k σ).marks (X.config y)
          (X.valPairs y N₀) • K.averagedContraction (X.valPairs y N₀)
            (Finsupp.single (X.config y) 1)) := by
    intro N₀ hN₀
    obtain ⟨hm, -, hs⟩ := mem_solvableMatchings.1 hN₀
    have hm' := isMatching_valPairs.2 hm
    rw [map_smul, K.averagedContraction_single_of_staged h1 h4 hm']
    rcases hU hm' with h0 | ⟨D, hD⟩
    · exact absurd h0 hs
    · rw [hD, residual_eq hD, toClassAlgebra_single, markProd, valPairs,
        Finset.prod_image fun P _ Q _ h => Sym2.map.injective Subtype.val_injective h,
        Nat.cast_prod]
      congr 1
      exact Finset.prod_congr rfl fun P _ => by rw [edge_valPairs]; rfl
  rw [K.selectionExpectation_single h1, map_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun N₀ _ _ => X.valPairs y N₀) (fun N₀ hN₀ _ => ?_)
    (fun N₀ _ _ N₀' _ _ h => Finset.image_injective (Sym2.map.injective Subtype.val_injective) h)
    (fun N hN hne => ?_) (fun N₀ hN₀ _ => hfg N₀ hN₀)
  · obtain ⟨hm, hc, -⟩ := mem_solvableMatchings.1 hN₀
    exact Finset.mem_filter.2 ⟨K.mem_matchings.2 (isMatching_valPairs.2 hm),
      posComplete_iff_completeFor.1 hc⟩
  · obtain ⟨hNm, hNc⟩ := Finset.mem_filter.1 hN
    have hNm' := K.mem_matchings.1 hNm
    obtain ⟨N₀, rfl⟩ := X.exists_valPairs_eq hNm'
    have hN₀ : N₀ ∈ X.solvableMatchings σ.required y := by
      refine mem_solvableMatchings.2 ⟨isMatching_valPairs.1 hNm',
        posComplete_iff_completeFor.2 hNc, fun h0 => hne ?_⟩
      rw [map_smul, K.averagedContraction_single_of_staged h1 h4 hNm', h0, map_zero, smul_zero]
    exact ⟨N₀, hN₀, by rw [hfg N₀ hN₀]; exact hne, rfl⟩

/-- **Lemma 4.8(2)**, *Matchings*: for a linear contraction system with (C1), (C2), (C4) and (U),
infinitely many positions, over a field of characteristic `0`, a selection `σ` with marks in `ℕ`
and a groupoid `Y` over `R_k` with finite hom-sets, finite in each degree,
`μ(E_σ(Y)) = E_σ[μ(Y)]`. -/
theorem series_matchingGroupoid [∀ y y' : Y, Finite (y ⟶ y')] (h1 : K.TypesKept)
    (h2 : K.Natural) (h4 : K.Staged) (hU : K.Unitary) (σ : Selection ℕ Ty)
    (hX : X.FiniteInEachDegree) :
    (X.matchingGroupoid h2 hU σ).series =
      coefficientwise (K.algebraSelectionExpectation (Selection.castMarks k σ)) X.series := by
  classical
  have hT : ∀ d, {κ : IsoClasses Y | X.degree κ.out = d}.Finite := hX
  rw [← algebraSeries_algebraValued]
  refine PowerSeries.ext fun d => ?_
  rw [coeff_algebraSeries_elements (X.matchingGroupoid h2 hU σ).algebraValued X.degree
      (fun g => X.degree_eq_of_hom g) (fun _ => rfl) d (hT d), coeff_coefficientwise,
    X.coeff_series d, finsum_mem_eq_finite_toFinset_sum _ (hT d),
    finsum_mem_eq_finite_toFinset_sum _ (hT d), map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hs : ∀ s : X.MarkedMatching σ κ.out,
      (X.matchingGroupoid h2 hU σ).algebraValued.weight
          ((X.markedMatchings h2 σ).elementsMk κ.out s) •
        (X.matchingGroupoid h2 hU σ).algebraValued.value
          ((X.markedMatchings h2 σ).elementsMk κ.out s) =
      X.weight κ.out • MonoidAlgebra.single
        (K.classOf (K.residual (X.config κ.out) (X.valPairs κ.out s.pairs))) 1 :=
    fun _ => rfl
  rw [Finset.sum_congr rfl fun s _ => hs s, ← Finset.smul_sum, X.sum_markedMatching σ κ.out
      (fun N => MonoidAlgebra.single (K.classOf (K.residual (X.config κ.out)
        (X.valPairs κ.out N))) 1),
    show MonoidAlgebra.single (K.classOf (X.config κ.out))
        (X.weight κ.out / Nat.card (κ.out ⟶ κ.out)) =
      (X.weight κ.out / Nat.card (κ.out ⟶ κ.out)) •
        K.toClassAlgebra (Finsupp.single (X.config κ.out) 1) by
      rw [toClassAlgebra_single, MonoidAlgebra.smul_single', mul_one],
    map_smul, K.algebraSelectionExpectation_toClassAlgebra h2,
    X.toClassAlgebra_selectionExpectation h1 h4 hU σ κ.out, smul_smul]
  simp only [Nat.cast_smul_eq_nsmul]
  rw [div_eq_mul_inv, mul_comm]

end MatchingSeries

/-! ## The groupoid `Fam(X)` of the families -/

variable (X) in
/-- The bijection of positions of the placed configurations of a morphism of families, a morphism
of `R_k`. -/
noncomputable def placedHom {F F' : IndexedFamily Y} (f : F ⟶ F') :
    K.ConfigurationHom ⟨X.placedConf F (X.placement F)⟩ ⟨X.placedConf F' (X.placement F')⟩ :=
  ⟨(X.placementPerm f).subtypeEquiv fun p => by
      rw [← X.placementPerm_smul f]
      exact K.mem_positions_smul.symm,
    X.placementPerm f, fun _ => rfl, X.placementPerm_smul f⟩

/-- The bijection of positions of a morphism of families moves a position by the permutation
of its placements. -/
theorem placedHom_apply {F F' : IndexedFamily Y} (f : F ⟶ F')
    (p : K.positions (X.placedConf F (X.placement F))) :
    ((X.placedHom f).toEquiv p : Pos) = X.placementPerm f p :=
  rfl

variable (X) in
/-- **The groupoid `Fam(X)`** of the finite families of objects of `X` (Paper I, Definition "The
two groupoids of a selection"), the empty family included, over `R_k`: a family `F` goes to the
product `C_F` of the configurations of its members, placed apart, a morphism to the bijection of
positions it gives, and the weights are multiplied and the degrees added. -/
noncomputable def familyGroupoid : K.GroupoidOver (IndexedFamily.{u, 0} Y) where
  proj :=
    { obj F := ⟨X.placedConf F (X.placement F)⟩
      map f := X.placedHom f
      map_id F := ConfigurationHom.ext (Equiv.ext fun p => Subtype.ext (by
        obtain ⟨x, hx⟩ := (X.mem_positions_placedConf (X.isPlacement_placement F)).1 p.2
        change X.placementPerm (𝟙 F) p = p
        rw [← hx, X.placementPerm_apply]
        exact congrArg (X.placedPos _ _) (IndexedFamily.posMap_id x)))
      map_comp {F _ _} f g := ConfigurationHom.ext (Equiv.ext fun p => Subtype.ext (by
        obtain ⟨x, hx⟩ := (X.mem_positions_placedConf (X.isPlacement_placement F)).1 p.2
        change X.placementPerm (f ≫ g) p = X.placementPerm g (X.placementPerm f p)
        rw [← hx, X.placementPerm_apply, X.placementPerm_apply, X.placementPerm_apply]
        exact congrArg (X.placedPos _ _) (IndexedFamily.posMap_comp f g x))) }
  weight F := X.toValued.indexedFamilies.weight F
  degree F := X.toValued.indexedFamilies.degree F
  weight_eq_of_hom f := X.toValued.indexedFamilies.weight_eq_of_hom f
  degree_eq_of_hom f := X.toValued.indexedFamilies.degree_eq_of_hom f

/-- `Fam(X)` has finite hom-sets when `X` has: its groupoid is that of the families. -/
theorem finite_hom_familyGroupoid [∀ y y' : Y, Finite (y ⟶ y')] (F F' : IndexedFamily.{u, 0} Y) :
    Finite (F ⟶ F') :=
  inferInstance

/-- The configuration of a family in `Fam(X)` is its placed configuration `C_F`. -/
theorem familyGroupoid_config (F : IndexedFamily.{u, 0} Y) :
    X.familyGroupoid.config F = X.placedConf F (X.placement F) :=
  rfl

/-- The weight of a family is the product `∏_v w(x_v)` of the weights of its members. -/
theorem familyGroupoid_weight (F : IndexedFamily.{u, 0} Y) :
    X.familyGroupoid.weight F = ∏ v, X.weight (F.member v) :=
  rfl

/-- The degree of a family is the sum `∑_v n(x_v)` of the degrees of its members. -/
theorem familyGroupoid_degree (F : IndexedFamily.{u, 0} Y) :
    X.familyGroupoid.degree F = ∑ v, X.degree (F.member v) :=
  rfl

variable (X) in
/-- The positions of a family are those of its placed configuration `C_F`: the bijection
`(v, r) ↦ π_v(r)` of its placement. -/
noncomputable def placedEquiv (F : IndexedFamily.{u, 0} Y) :
    X.FamPos F ≃ X.familyGroupoid.positionsFunctor.obj F :=
  Equiv.ofBijective
    (fun x => ⟨X.placedPos F (X.placement F) x,
      (X.mem_positions_placedConf (X.isPlacement_placement F)).2 ⟨x, rfl⟩⟩)
    ⟨fun _ _ h => X.isPlacement_placement F (congrArg Subtype.val h), fun p => by
      obtain ⟨x, hx⟩ := (X.mem_positions_placedConf (X.isPlacement_placement F)).1 p.2
      exact ⟨x, Subtype.ext hx⟩⟩

/-- `placedEquiv` sends a position `(v, r)` of a family to its placed position `π_v(r)`. -/
theorem placedEquiv_apply (F : IndexedFamily.{u, 0} Y) (x : X.FamPos F) :
    (X.placedEquiv F x : Pos) = X.placedPos F (X.placement F) x :=
  rfl

/-- **Lemma 4.8(1)**, *Copies*, finiteness: for `X` with degrees at least `1`, finite in each
degree, `Fam(X)` is finite in each degree. -/
theorem FiniteInEachDegree.familyGroupoid (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) : X.familyGroupoid.FiniteInEachDegree :=
  ValuedGroupoid.FiniteInEachDegree.indexedFamilies X.toValued hn hX

/-- **Lemma 4.8(1)**, *Copies*: for `X` with finite hom-sets and degrees at least `1`, finite in
each degree, over a field of characteristic `0`, `μ(Fam(X)) = e^{μ(X)}`. -/
theorem series_familyGroupoid [CharZero k] [∀ y y' : Y, Finite (y ⟶ y')]
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    X.familyGroupoid.series = seriesExp X.series := by
  change X.familyGroupoid.toValued.series = seriesExp X.toValued.series
  rw [ValuedGroupoid.seriesExp_series_indexedFamilies X.toValued hn hX]
  exact ValuedGroupoid.series_eq_of_fullyFaithful (G := 𝟭 _)
    ⟨fun _ => rfl, fun _ => rfl, fun F => X.classOf_placedConf (X.isPlacement_placement F)⟩
    (Functor.FullyFaithful.id _)

/-! ## The execution `Int_σ(X)` -/

variable (X) in
/-- The pairs of positions of a family that a set of pairs of positions of its placed
configuration `C_F` gives, along `placedEquiv`. -/
noncomputable def famPairs (F : IndexedFamily.{u, 0} Y)
    (N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))) : Finset (Sym2 (X.FamPos F)) :=
  N.image (Sym2.map (X.placedEquiv F).symm)

section FamPairs

variable {F F' : IndexedFamily.{u, 0} Y}

/-- `famPairs` is injective. -/
theorem famPairs_injective : Function.Injective (X.famPairs F) :=
  Finset.image_injective (Sym2.map.injective (X.placedEquiv F).symm.injective)

/-- `famPairs` undoes moving the pairs of positions of a family along `placedEquiv`. -/
theorem famPairs_image_placedEquiv (N : Finset (Sym2 (X.FamPos F))) :
    X.famPairs F (N.image (Sym2.map (X.placedEquiv F))) = N := by
  rw [famPairs, Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := N)]
  refine Finset.image_congr fun P _ => ?_
  rw [Function.comp_apply, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id]

/-- The placed pairs of `famPairs F N` are the pairs of `N` in `Pos`. -/
theorem image_placedPos_famPairs (N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))) :
    (X.famPairs F N).image (Sym2.map (X.placedPos F (X.placement F))) =
      X.familyGroupoid.valPairs F N := by
  rw [famPairs, valPairs, Finset.image_image]
  refine Finset.image_congr fun P _ => ?_
  rw [Function.comp_apply, Sym2.map_map]
  congr 1
  funext p
  exact congrArg Subtype.val ((X.placedEquiv F).apply_symm_apply p)

/-- `placedEquiv` keeps the types. -/
theorem famTyp_placedEquiv_symm (p : X.familyGroupoid.positionsFunctor.obj F) :
    X.famTyp F ((X.placedEquiv F).symm p) = K.typ (X.familyGroupoid.config F) p := by
  obtain ⟨x, rfl⟩ := (X.placedEquiv F).surjective p
  rw [Equiv.symm_apply_apply]
  exact (X.typ_placedConf (X.isPlacement_placement F) x).symm

/-- `famPairs` carries the matchings of `C_F` to the matchings of the family, and back. -/
theorem isFamMatching_famPairs {N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))} :
    X.IsFamMatching F (X.famPairs F N) ↔ X.familyGroupoid.IsPosMatching F N :=
  isMatchingOf_image_iff (X.placedEquiv F).symm.injective
    (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) X.famTyp_placedEquiv_symm N

/-- `famPairs` carries the sets of pairs complete for `q` to those of the family, and back. -/
theorem famComplete_famPairs (q : Set Ty)
    {N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))} :
    X.FamComplete q F (X.famPairs F N) ↔ X.familyGroupoid.PosComplete q F N := by
  constructor
  · intro h r hr
    rw [← X.famTyp_placedEquiv_symm] at hr
    obtain ⟨_, hP', hrP'⟩ := h _ hr
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨r', hr', hrr'⟩ := Sym2.mem_map.1 hrP'
    exact ⟨P, hP, (X.placedEquiv F).symm.injective hrr' ▸ hr'⟩
  · intro h x hx
    obtain ⟨P, hP, hxP⟩ := h (X.placedEquiv F x) (by
      rw [← X.famTyp_placedEquiv_symm, Equiv.symm_apply_apply]
      exact hx)
    exact ⟨_, Finset.mem_image_of_mem _ hP,
      Sym2.mem_map.2 ⟨_, hxP, Equiv.symm_apply_apply _ x⟩⟩

/-- The product of the marks of `famPairs F N` is that of the pairs of `N`. -/
theorem famMarks_famPairs (m : Sym2 Ty → k)
    (N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))) :
    X.famMarks m F (X.famPairs F N) = ∏ P ∈ N, m (X.familyGroupoid.posEdge F P) := by
  rw [famMarks, famMarksOver, famPairs,
    Finset.prod_image fun P _ Q _ h => Sym2.map.injective (X.placedEquiv F).symm.injective h]
  refine Finset.prod_congr rfl fun P _ => congrArg m ?_
  rw [Sym2.map_map]
  exact congrArg (fun f => Sym2.map f P) (funext fun p => X.famTyp_placedEquiv_symm p)

/-- Read through `placedEquiv`, the bijection of positions of a morphism of families is its map
of positions `posMap`. -/
theorem posEquiv_placedEquiv (f : F ⟶ F') (x : X.FamPos F) :
    X.familyGroupoid.posEquiv f (X.placedEquiv F x) = X.placedEquiv F' (X.posMap f x) :=
  Subtype.ext (X.placementPerm_apply f x)

/-- `famPairs` carries the image of `N` under a morphism of `Fam(X)` to the image under its
map of positions. -/
theorem famPairs_image (f : F ⟶ F')
    (N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))) :
    X.famPairs F' (N.image (Sym2.map (X.familyGroupoid.posEquiv f))) =
      (X.famPairs F N).image (Sym2.map (X.posMap f)) := by
  rw [famPairs, famPairs, Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun P _ => ?_
  simp only [Function.comp_apply, Sym2.map_map]
  congr 1
  funext p
  obtain ⟨x, rfl⟩ := (X.placedEquiv F).surjective p
  show (X.placedEquiv F').symm (X.familyGroupoid.posEquiv f (X.placedEquiv F x)) =
    X.posMap f ((X.placedEquiv F).symm (X.placedEquiv F x))
  rw [posEquiv_placedEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The contraction of a family along `famPairs F N` is that of `C_F` along `N`. -/
theorem famContract_famPairs (N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))) :
    X.famContract F (X.famPairs F N) =
      K.contract (X.familyGroupoid.config F) (X.familyGroupoid.valPairs F N) := by
  rw [famContract, image_placedPos_famPairs]
  rfl

/-- The residual of a family along `famPairs F N` is that of `C_F` along `N`. -/
theorem famResidual_famPairs (N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))) :
    X.famResidual F (X.famPairs F N) =
      K.residual (X.familyGroupoid.config F) (X.familyGroupoid.valPairs F N) := by
  rw [famResidual, image_placedPos_famPairs]
  rfl

end FamPairs

variable (X) in
/-- **The execution `Int_σ(X)`** of a selection `σ` with marks in `ℕ` (Paper I, Definition "The
two groupoids of a selection"), under (C2): the full subgroupoid of `E_σ(Fam(X))` on the families
that are nonempty and connected by their matchings. -/
abbrev Execution (h2 : K.Natural) (σ : Selection ℕ Ty) : Type _ :=
  FullSubgroupoid (X.familyGroupoid.Matchings h2 σ) fun e =>
    IndexedFamily.FamConnected X.positionsFunctor e.obj (X.famPairs e.obj e.val.pairs)

variable (X) in
/-- **The execution `Int_σ(X)` over `R_k`**, under (C2) and (U): over `R_k` by the residual, with
the weight `w(Γ) = ∏_v w(x_v)` and the degree `n(Γ) = ∑_v n(x_v)` of the family. -/
noncomputable def executionGroupoid (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) :
    K.GroupoidOver (X.Execution h2 σ) where
  proj := FullSubgroupoid.incl _ _ ⋙ X.familyGroupoid.matchingResidual h2 hU σ
  weight a := X.familyGroupoid.weight a.1.obj
  degree a := X.familyGroupoid.degree a.1.obj
  weight_eq_of_hom g := X.familyGroupoid.weight_eq_of_hom g.hom.hom
  degree_eq_of_hom g := X.familyGroupoid.degree_eq_of_hom g.hom.hom

variable (X) in
/-- `Int_σ(X)` has finite hom-sets when `X` has. -/
theorem finite_hom_execution [∀ y y' : Y, Finite (y ⟶ y')] (h2 : K.Natural) (σ : Selection ℕ Ty)
    (a b : X.Execution h2 σ) : Finite (a ⟶ b) :=
  inferInstance

/-- **Lemma 4.8(3)**, *Execution*, finiteness: under (C2) and (U), for `X` with degrees at least
`1`, finite in each degree, `Int_σ(X)` is finite in each degree. -/
theorem FiniteInEachDegree.executionGroupoid (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) :
    (X.executionGroupoid h2 hU σ).FiniteInEachDegree :=
  ValuedGroupoid.FiniteInEachDegree.restrict
    ((FiniteInEachDegree.familyGroupoid hn hX).matchingGroupoid h2 hU σ) _

/-! ## The valued groupoids of the connected marked matchings -/

variable (X) in
open Classical in
/-- The value of a set of pairs of positions of a placed family: the class of its residual when
the family is connected by it, `0` otherwise. -/
noncomputable def connectedValue (F : IndexedFamily.{u, 0} Y)
    (N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))) : K.ClassAlgebra :=
  if IndexedFamily.FamConnected X.positionsFunctor F (X.famPairs F N) then
    MonoidAlgebra.single
      (K.classOf (K.residual (X.familyGroupoid.config F) (X.familyGroupoid.valPairs F N))) 1
  else 0

/-- The value of a set of pairs that connects the family is the class of its residual. -/
theorem connectedValue_of_connected {F : IndexedFamily.{u, 0} Y}
    {N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))}
    (h : IndexedFamily.FamConnected X.positionsFunctor F (X.famPairs F N)) :
    X.connectedValue F N = MonoidAlgebra.single
      (K.classOf (K.residual (X.familyGroupoid.config F) (X.familyGroupoid.valPairs F N))) 1 := by
  rw [connectedValue, ite_eq_left h]

/-- The value of a set of pairs that does not connect the family is `0`. -/
theorem connectedValue_of_not_connected {F : IndexedFamily.{u, 0} Y}
    {N : Finset (Sym2 (X.familyGroupoid.positionsFunctor.obj F))}
    (h : ¬ IndexedFamily.FamConnected X.positionsFunctor F (X.famPairs F N)) :
    X.connectedValue F N = 0 := by
  rw [connectedValue, ite_eq_right h]

/-- Under (C2) and (U), a morphism of families keeps the value of a marked matching. -/
theorem connectedValue_map (h2 : K.Natural) (hU : K.Unitary) {τ : Selection ℕ Ty}
    {F F' : IndexedFamily.{u, 0} Y} (f : F ⟶ F') (s : X.familyGroupoid.MarkedMatching τ F) :
    X.connectedValue F' (s.map h2 f).pairs = X.connectedValue F s.pairs := by
  have hc : IndexedFamily.FamConnected X.positionsFunctor F' (X.famPairs F' (s.map h2 f).pairs) ↔
      IndexedFamily.FamConnected X.positionsFunctor F (X.famPairs F s.pairs) := by
    rw [MarkedMatching.map_pairs, famPairs_image]
    exact IndexedFamily.famConnected_image (S := X.positionsFunctor) f (X.famPairs F s.pairs)
  by_cases h : IndexedFamily.FamConnected X.positionsFunctor F (X.famPairs F s.pairs)
  · rw [connectedValue_of_connected h, connectedValue_of_connected (hc.2 h)]
    have hr : K.classOf (K.residual (X.familyGroupoid.config F') (s.map h2 f).valPairs) =
        K.classOf (K.residual (X.familyGroupoid.config F) s.valPairs) := by
      rw [s.residual_map h2 hU f, K.classOf_smul]
    exact congrArg (MonoidAlgebra.single · 1) hr
  · rw [connectedValue_of_not_connected h,
      connectedValue_of_not_connected fun h' => h (hc.1 h')]

variable (X) in
/-- The valued groupoid on `E_τ(Fam(X))` of the connected marked matchings with the weights
`(∏_{λ ∈ N} m(λ)) w(F)`: the class of the residual as value on the marked matchings whose family is
nonempty and connected by them, `0` on the others. -/
noncomputable def connectedMatchingValued (h2 : K.Natural) (hU : K.Unitary) (τ : Selection ℕ Ty)
    (m : Sym2 Ty → ℕ) : ValuedGroupoid k K.ClassAlgebra (X.familyGroupoid.Matchings h2 τ) where
  weight e := X.familyGroupoid.markCount m e.obj e.val.pairs * X.familyGroupoid.weight e.obj
  degree e := X.familyGroupoid.degree e.obj
  value e := X.connectedValue e.obj e.val.pairs
  weight_eq_of_hom {e e'} g := by
    rw [← g.map_val, markedMatchings_map, MarkedMatching.map_pairs, markCount_image,
      X.familyGroupoid.weight_eq_of_hom g.hom]
  degree_eq_of_hom g := X.familyGroupoid.degree_eq_of_hom g.hom
  value_eq_of_hom {e e'} g :=
    (congrArg (fun s => X.connectedValue e'.obj s.pairs) g.map_val).symm.trans
      (X.connectedValue_map h2 hU g.hom e.val)

/-- The series of `Int_σ(X)` is that of the connected marked matchings of `E_σ(Fam(X))`. -/
theorem series_executionGroupoid_eq (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) :
    (X.executionGroupoid h2 hU σ).series =
      (X.connectedMatchingValued h2 hU σ fun _ => 1).algebraSeries := by
  rw [← ValuedGroupoid.algebraSeries_restrict (X.connectedMatchingValued h2 hU σ fun _ => 1)
    (P := fun e => IndexedFamily.FamConnected X.positionsFunctor e.obj
      (X.famPairs e.obj e.val.pairs))
    fun e he => by
      by_contra h
      exact he (connectedValue_of_not_connected h)]
  exact (ValuedGroupoid.algebraSeries_eq_series (X := (X.executionGroupoid h2 hU σ).toValued)
    (fun a => by
      change X.familyGroupoid.markCount (fun _ => 1) a.1.obj a.1.val.pairs * _ = _
      rw [markCount_one, one_mul]
      rfl)
    (fun _ => rfl) fun a => connectedValue_of_connected a.2).symm

variable (X) in
/-- **The valued groupoid of Lemma 4.8(5)**: `Int_σ̄(X)`, for `σ̄ = (min(m, 1), q)`, with the
weights `(∏_{λ ∈ N_Γ} m(λ)) w(Γ)`, the degrees `n(Γ)` and the classes `res(Γ)` as values. -/
noncomputable def markedExecution (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) :
    ValuedGroupoid k K.Classes (X.Execution h2 σ.truncMarks) where
  weight a := X.familyGroupoid.markCount σ.marks a.1.obj a.1.val.pairs *
    X.familyGroupoid.weight a.1.obj
  degree a := (X.executionGroupoid h2 hU σ.truncMarks).degree a
  value a := (X.executionGroupoid h2 hU σ.truncMarks).toValued.value a
  weight_eq_of_hom g :=
    (X.connectedMatchingValued h2 hU σ.truncMarks σ.marks).weight_eq_of_hom g.hom
  degree_eq_of_hom g := (X.executionGroupoid h2 hU σ.truncMarks).degree_eq_of_hom g
  value_eq_of_hom g := (X.executionGroupoid h2 hU σ.truncMarks).toValued.value_eq_of_hom g

/-- The weight of `Γ` in the valued groupoid of Lemma 4.8(5) is
`(∏_{λ ∈ N_Γ} m(λ)) ∏_v w(x_v)`. -/
theorem markedExecution_weight (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty)
    (a : X.Execution h2 σ.truncMarks) :
    (X.markedExecution h2 hU σ).weight a =
      (∏ P ∈ a.1.val.pairs, (σ.marks (X.familyGroupoid.posEdge a.1.obj P) : k)) *
        ∏ v, X.weight (a.1.obj.member v) :=
  rfl

/-- The value of `Γ` in the valued groupoid of Lemma 4.8(5) is the class of its residual. -/
theorem markedExecution_value (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty)
    (a : X.Execution h2 σ.truncMarks) :
    (X.markedExecution h2 hU σ).value a =
      K.classOf (K.residual (X.familyGroupoid.config a.1.obj) a.1.val.valPairs) :=
  rfl

/-- **Lemma 4.8(5)**, finiteness: under (C2) and (U), for `X` with degrees at least `1`, finite in
each degree, the valued groupoid of Lemma 4.8(5) is finite in each degree, as `Int_σ̄(X)` is, with
the same degrees; so the sum over its classes is finite in each degree. -/
theorem FiniteInEachDegree.markedExecution (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) :
    (X.markedExecution h2 hU σ).FiniteInEachDegree :=
  FiniteInEachDegree.executionGroupoid hn hX h2 hU σ.truncMarks

/-- The series of the valued groupoid of Lemma 4.8(5) is that of the connected marked matchings of
`E_σ̄(Fam(X))` with the weights `(∏_{λ ∈ N} m(λ)) w(F)`. -/
theorem series_markedExecution (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) :
    (X.markedExecution h2 hU σ).series =
      (X.connectedMatchingValued h2 hU σ.truncMarks σ.marks).algebraSeries := by
  rw [← ValuedGroupoid.algebraSeries_restrict
    (X.connectedMatchingValued h2 hU σ.truncMarks σ.marks)
    (P := fun e => IndexedFamily.FamConnected X.positionsFunctor e.obj
      (X.famPairs e.obj e.val.pairs))
    fun e he => by
      by_contra h
      exact he (connectedValue_of_not_connected h)]
  exact (ValuedGroupoid.algebraSeries_eq_series (X := X.markedExecution h2 hU σ)
    (fun _ => rfl) (fun _ => rfl) fun a => connectedValue_of_connected a.2).symm

section ExecutionSeries

variable [CharZero k]

/-- **The count behind Lemma 4.8(3)**, family by family: under (C1), (C2), (C4) and (U), the
connected marked matchings of a family, each with the class of its residual, sum to the connected
interactions of Theorem 3.15 with the marks of `σ` in the field, each with its weight `m(N) w(F)`
and its value. -/
theorem sum_connectedMatchingValued (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (hU : K.Unitary) (σ : Selection ℕ Ty) (F : IndexedFamily.{u, 0} Y) :
    ∑ s : (X.familyGroupoid.markedMatchings h2 σ).obj F,
        (X.connectedMatchingValued h2 hU σ fun _ => 1).weight
            ((X.familyGroupoid.markedMatchings h2 σ).elementsMk F s) •
          (X.connectedMatchingValued h2 hU σ fun _ => 1).value
            ((X.familyGroupoid.markedMatchings h2 σ).elementsMk F s) =
      ∑ A : (X.interactionProperty (Selection.castMarks k σ)).connected.pairSets.obj F,
        (X.connectedValued h1 h2 (Selection.castMarks k σ)).weight
            ((X.interactionProperty (Selection.castMarks k σ)).connected.pairSets.elementsMk F A) •
          (X.connectedValued h1 h2 (Selection.castMarks k σ)).value
            ((X.interactionProperty (Selection.castMarks k σ)).connected.pairSets.elementsMk
              F A) := by
  classical
  have hL : ∀ s : X.familyGroupoid.MarkedMatching σ F,
      (X.connectedMatchingValued h2 hU σ fun _ => 1).weight
            ((X.familyGroupoid.markedMatchings h2 σ).elementsMk F s) •
          (X.connectedMatchingValued h2 hU σ fun _ => 1).value
            ((X.familyGroupoid.markedMatchings h2 σ).elementsMk F s) =
        X.familyGroupoid.weight F • X.connectedValue F s.pairs := fun s => by
    change (X.familyGroupoid.markCount (fun _ => 1) F s.pairs * _) • _ = _
    rw [markCount_one, one_mul]
    rfl
  rw [Finset.sum_congr rfl fun s _ => hL s,
    X.familyGroupoid.sum_markedMatching σ F fun N =>
      X.familyGroupoid.weight F • X.connectedValue F N]
  have hconn : ∀ N ∈ X.familyGroupoid.solvableMatchings σ.required F,
      IndexedFamily.FamConnected X.positionsFunctor F (X.famPairs F N) →
      (∏ P ∈ N, σ.marks (X.familyGroupoid.posEdge F P)) •
          (X.familyGroupoid.weight F • X.connectedValue F N) =
        (X.famMarks (Selection.castMarks k σ).marks F (X.famPairs F N) *
          X.familyGroupoid.weight F) • X.famValue F (X.famPairs F N) := by
    intro N hN hc
    obtain ⟨hm, -, hs⟩ := mem_solvableMatchings.1 hN
    rw [connectedValue_of_connected hc, X.famValue_eq_single h1 h4 hU
        (isFamMatching_famPairs.2 hm) (by rw [famContract_famPairs]; exact hs),
      famResidual_famPairs, famMarks_famPairs, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      Nat.cast_prod]
    rfl
  have hnconn : ∀ N, ¬ IndexedFamily.FamConnected X.positionsFunctor F (X.famPairs F N) →
      (∏ P ∈ N, σ.marks (X.familyGroupoid.posEdge F P)) •
          (X.familyGroupoid.weight F • X.connectedValue F N) = 0 := by
    intro N hc
    rw [connectedValue_of_not_connected hc, smul_zero, smul_zero]
  refine Finset.sum_bij_ne_zero
    (fun N hN hne => ⟨⟨X.famPairs F N, fun _ => ()⟩, ?_⟩)
    (fun _ _ _ => Finset.mem_univ _)
    (fun N _ _ N' _ _ h => X.famPairs_injective (congrArg (fun A => A.1.pairs) h))
    (fun A _ hne => ?_) (fun N hN hne => ?_)
  · have hc : IndexedFamily.FamConnected X.positionsFunctor F (X.famPairs F N) := by
      by_contra hc
      exact hne (hnconn N hc)
    obtain ⟨hm, hcomp, -⟩ := mem_solvableMatchings.1 hN
    refine ⟨⟨isFamMatching_famPairs.2 hm, (famComplete_famPairs _).2 hcomp, fun h0 => hne ?_⟩, hc⟩
    rw [hconn N hN hc, h0, zero_mul, zero_smul]
  · have hA := A.2
    have hfam : X.famPairs F (A.1.pairs.image (Sym2.map (X.placedEquiv F))) = A.1.pairs :=
      X.famPairs_image_placedEquiv _
    have hval : X.famValue F A.1.pairs ≠ 0 := fun h0 => hne (by
      change (X.famMarks _ F A.1.pairs * _) • X.famValue F A.1.pairs = 0
      rw [h0, smul_zero])
    have hmem : A.1.pairs.image (Sym2.map (X.placedEquiv F)) ∈
        X.familyGroupoid.solvableMatchings σ.required F := by
      refine mem_solvableMatchings.2 ⟨isFamMatching_famPairs.1 (by rw [hfam]; exact hA.1.1),
        (famComplete_famPairs _).1 (by rw [hfam]; exact hA.1.2.1), ?_⟩
      rw [← famContract_famPairs, hfam]
      exact X.famContract_ne_zero h1 h4 hA.1.1 hval
    have hc : IndexedFamily.FamConnected X.positionsFunctor F
        (X.famPairs F (A.1.pairs.image (Sym2.map (X.placedEquiv F)))) := by
      rw [hfam]
      exact hA.2
    refine ⟨_, hmem, ?_, ?_⟩
    · rw [hconn _ hmem hc, hfam]
      exact hne
    · exact Subtype.ext (IndexedFamily.MarkedPairs.ext hfam (funext fun _ => rfl))
  · have hc : IndexedFamily.FamConnected X.positionsFunctor F (X.famPairs F N) := by
      by_contra hc
      exact hne (hnconn N hc)
    exact hconn N hN hc

/-- **Lemma 4.8(3)**, *Execution*: for a linear contraction system with (C1)–(C4) and (U),
infinitely many positions, over a field of characteristic `0`, a selection `σ` with marks in `ℕ`
and a groupoid `X` over `R_k` with finite hom-sets and degrees at least `1`, finite in each
degree, `μ(Int_σ(X)) = log E_σ[e^{μ(X)}]`. -/
theorem series_executionGroupoid [∀ y y' : Y, Finite (y ⟶ y')] (h1 : K.TypesKept)
    (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) (hU : K.Unitary) (σ : Selection ℕ Ty)
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    (X.executionGroupoid h2 hU σ).series =
      seriesLog (coefficientwise (K.algebraSelectionExpectation (Selection.castMarks k σ))
        (seriesExp X.series)) := by
  rw [X.seriesLog_coefficientwise_seriesExp h1 h2 h3 (Selection.castMarks k σ) hn hX,
    series_executionGroupoid_eq]
  have hT : ∀ d, {κ : IsoClasses (IndexedFamily.{u, 0} Y) |
      X.familyGroupoid.degree κ.out = d}.Finite := FiniteInEachDegree.familyGroupoid hn hX
  refine PowerSeries.ext fun d => ?_
  rw [coeff_algebraSeries_elements (X.connectedMatchingValued h2 hU σ fun _ => 1)
      X.familyGroupoid.degree (fun g => X.familyGroupoid.degree_eq_of_hom g) (fun _ => rfl) d
      (hT d),
    coeff_algebraSeries_elements (X.connectedValued h1 h2 (Selection.castMarks k σ))
      X.familyGroupoid.degree (fun g => X.familyGroupoid.degree_eq_of_hom g) (fun _ => rfl) d
      (hT d)]
  refine finsum_mem_congr rfl fun κ _ => ?_
  rw [X.sum_connectedMatchingValued h1 h2 h4 hU σ κ.out]

/-- **Lemma 4.8(5)**, *Marks*: under (C2) and (U), for `X` with finite hom-sets and degrees at
least `1`, finite in each degree, over a field of characteristic `0`, with
`σ̄ = (min(m, 1), q)`, `μ(Int_σ(X)) = ∑_{[Γ]} (∏_{λ ∈ N_Γ} m(λ)) w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`,
over the classes of `Int_σ̄(X)`. -/
theorem series_executionGroupoid_eq_markedExecution [∀ y y' : Y, Finite (y ⟶ y')]
    (h2 : K.Natural) (hU : K.Unitary) (σ : Selection ℕ Ty) (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) :
    (X.executionGroupoid h2 hU σ).series = (X.markedExecution h2 hU σ).series := by
  classical
  rw [series_executionGroupoid_eq, series_markedExecution]
  have hT : ∀ d, {κ : IsoClasses (IndexedFamily.{u, 0} Y) |
      X.familyGroupoid.degree κ.out = d}.Finite := FiniteInEachDegree.familyGroupoid hn hX
  refine PowerSeries.ext fun d => ?_
  rw [coeff_algebraSeries_elements (X.connectedMatchingValued h2 hU σ fun _ => 1)
      X.familyGroupoid.degree (fun g => X.familyGroupoid.degree_eq_of_hom g) (fun _ => rfl) d
      (hT d),
    coeff_algebraSeries_elements (X.connectedMatchingValued h2 hU σ.truncMarks σ.marks)
      X.familyGroupoid.degree (fun g => X.familyGroupoid.degree_eq_of_hom g) (fun _ => rfl) d
      (hT d)]
  refine finsum_mem_congr rfl fun κ _ => ?_
  have hL : ∀ (τ : Selection ℕ Ty) (m : Sym2 Ty → ℕ) (s : X.familyGroupoid.MarkedMatching τ κ.out),
      (X.connectedMatchingValued h2 hU τ m).weight
            ((X.familyGroupoid.markedMatchings h2 τ).elementsMk κ.out s) •
          (X.connectedMatchingValued h2 hU τ m).value
            ((X.familyGroupoid.markedMatchings h2 τ).elementsMk κ.out s) =
        (X.familyGroupoid.markCount m κ.out s.pairs * X.familyGroupoid.weight κ.out) •
          X.connectedValue κ.out s.pairs := fun _ _ _ => rfl
  rw [Finset.sum_congr rfl fun s _ => hL σ (fun _ => 1) s,
    Finset.sum_congr rfl fun s _ => hL σ.truncMarks σ.marks s,
    X.familyGroupoid.sum_markedMatching σ κ.out fun N =>
      (X.familyGroupoid.markCount (fun _ => 1) κ.out N * X.familyGroupoid.weight κ.out) •
        X.connectedValue κ.out N,
    X.familyGroupoid.sum_markedMatching σ.truncMarks κ.out fun N =>
      (X.familyGroupoid.markCount σ.marks κ.out N * X.familyGroupoid.weight κ.out) •
        X.connectedValue κ.out N]
  congr 1
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [markCount_one, one_mul, ← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    smul_smul]
  congr 1
  rw [markCount, ← mul_assoc]
  congr 1
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ => ?_
  have hmin : ∀ n : ℕ, min n 1 * n = n := fun n => by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.zero_min, zero_mul]
    · rw [min_eq_right h, one_mul]
  rw [← Nat.cast_mul, Selection.truncMarks_marks, hmin]

end ExecutionSeries

end GroupoidOver

end LinearContractionSystem

end Contraction
