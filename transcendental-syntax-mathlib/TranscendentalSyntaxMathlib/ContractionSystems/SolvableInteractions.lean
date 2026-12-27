import TranscendentalSyntaxMathlib.ContractionSystems.BaseChangeCorrespondence
import TranscendentalSyntaxMathlib.ContractionSystems.SelectionGroupoids

/-!
# Paper I's execution among the connected interactions

Paper II (Algebra) at main 67ceca11, Theorem 3.15, *Contraction correspondence* (ALG-022), its
statement under (C4) and (U): the classes of the connected interactions of nonzero value are those
of Paper I's execution `Int_σ̄(X)` of the selection `σ̄` that puts one mark on each pair with a
nonzero mark and requires `q`, which is `(B, R)` for `cp_{B,R} e^{D_B}`, and the value of each is
the class of its residual. It holds for a linear contraction system that satisfies (C1)–(C4) and
(U), with infinitely many positions, over a field of characteristic `0`, for marks in the field,
and, on the base change, for marks in a field `L` that contains `k`, among them `k[τ]` read in
`k(τ)`. Paper I's execution `Int_σ̄(X)` is the full subgroupoid of the groupoid `E_σ̄(Fam(X))` of
the marked matchings (`GroupoidOver.Execution`, `SelectionGroupoids.lean`).

* `Selection.supportMarks`: **the selection `σ̄`** of a selection `σ = (m, q)`, with one mark on
  each pair with a nonzero mark, and the required types `q`.
  * For marks in `ℕ` read in characteristic `0`, it is the selection `(min(m, 1), q)` of
    Lemma 4.8(5) (`Selection.supportMarks_castMarks`); so `σ̄` of `σ̄`, read in characteristic
    `0`, is `σ̄` (`Selection.supportMarks_castMarks_supportMarks`).
  * For `cp_{B,R} e^{D_B}`, it is the selection `(B, R)` with its marks in `ℕ`
    (`supportMarks_selectionOn`).
  * For marks read along a map that sends only `0` to `0`, such as `k[τ] → k(τ)`, it is that of
    the marks (`Selection.supportMarks_comp`; for `k[τ] → k(τ)`,
    `Selection.supportMarks_fractionRing`).
* `GroupoidOver.SolvableInteractions σ`: the full subgroupoid of the connected interactions of `σ`
  on the *solvable* ones, whose contraction `C_F/N` is not `0`. For `(B, R)` it is
  `Int_{B,R}(X)` (`GroupoidOver.Accepted`).
* `GroupoidOver.executionEquivSolvable`: under (C2), **`Int_σ̄(X)` is the groupoid of the solvable
  connected interactions of `σ`**, by an equivalence of groupoids.
  * An element `(F, N, c)` of `Int_σ̄(X)` gives the interaction `(F, N)`
    (`GroupoidOver.executionToSolvable`).
  * This reading is faithful, and full since the marks `c` are all `1`
    (`GroupoidOver.executionToSolvableFullyFaithful`, with
    `GroupoidOver.MarkedMatching.ext_of_marks_le_one`).
  * Every solvable connected interaction of `σ` comes from an element of `Int_σ̄(X)`
    (`GroupoidOver.solvableExecution` and `GroupoidOver.solvableExecutionHom`).
  * For `(B, R)`, `Int_σ̄(X)` is `Int_{B,R}(X)` (`GroupoidOver.executionEquivAccepted`).
* `GroupoidOver.famValue_ne_zero_iff`: under (C1), (C4) and (U), **a connected interaction has a
  nonzero value exactly when it is solvable**. Its value is then the class of its residual
  (`GroupoidOver.famValue_eq_single`, `Executions.lean`; for the elements of `Int_σ̄(X)`,
  `GroupoidOver.connectedValued_value_executionToSolvable`).
* `GroupoidOver.markedExecutionGroupoid` and `GroupoidOver.series_markedExecutionGroupoid`:
  **the sum of Theorem 3.15 over the classes of `Int_σ̄(X)`**. `Int_σ̄(X)` lies over `R_k` by the
  residual functor (`GroupoidOver.markedExecutionGroupoid_config`), with the weights `m(N) w(Γ)`
  (`GroupoidOver.markedExecutionGroupoid_weight`), and its series is `log cp_q e^{D_m} e^{μ(X)}`.
* `GroupoidOver.series_markedExecutionGroupoid_castMarks`: for marks in `ℕ` read in `k`, **the sum
  of Theorem 3.15 is that of Lemma 4.8(5)**, with no finiteness asked. Its `σ̄` is
  `(min(m, 1), q)` (`Selection.supportMarks_castMarks`); Paper I's execution of a selection is
  that of an equal selection (`GroupoidOver.MarkedMatching.cast`, `GroupoidOver.executionCast`,
  full and faithful by `GroupoidOver.executionCastFullyFaithful`, an equivalence
  `GroupoidOver.executionCastEquiv`); and along it the weights `(∏_{λ ∈ N} m(λ)) w(Γ)`, the
  degrees and the values agree.
* For marks in a field `L` that contains `k`, on the base change `𝕂_L`:
  * a matching is solvable in `𝕂_L` exactly when it is in `𝕂` (`baseChange_contract_eq_zero_iff`);
  * so Paper I's execution of `X` read in `L` is `Int_τ(X)`
    (`GroupoidOver.executionBaseChangeEquiv`): the marked matchings are the same
    (`GroupoidOver.MarkedMatching.baseChange` and `GroupoidOver.MarkedMatching.ofBaseChange`),
    and the reading (`GroupoidOver.executionBaseChange`) is full and faithful
    (`GroupoidOver.executionBaseChangeFullyFaithful`);
  * `Int_σ̄(X)` is the groupoid of the solvable connected interactions of `X` read in `L`
    (`GroupoidOver.executionEquivSolvableBaseChange`);
  * the sum is over the classes of the execution of `X` read in `L`
    (`GroupoidOver.series_markedExecutionGroupoid_baseChange`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`: `Selection` with
`mk`, its fields, `ext` and `castMarks` (`Selections.lean`); `seriesExp` and `seriesLog`
(`PowerSeries.lean`); `GroupoidOver` with its fields (`GroupoidsOver.lean`); `ValuedGroupoid` with
its fields, `Keeps.mk`, `series` and `series_eq_of_fullyFaithful` (`GroupoidSeries.lean`);
`ValuedGroupoid.algebraTerm` (`FibredSeries.lean`); `FullSubgroupoid`, `FullSubgroupoid.incl`,
`FullSubgroupoid.fullyFaithfulIncl`, `ValuedGroupoid.comap`, `ValuedGroupoid.keeps_comap`,
`ValuedGroupoid.algebraSeries_eq_of_fullyFaithful_of_term` and
`ValuedGroupoid.algebraSeries_eq_series` (`FullSubgroupoids.lean`); `IndexedFamily` with its
fields, and `ValuedGroupoid.indexedFamilies` (`IndexedFamilies.lean`); and
`IndexedFamily.FamConnected`, `MarkedPairs` with `mk`, its fields, `ext` and `map_id`,
`PairProperty.pairSets_map_val` and `PairProperty.val_eq_map_of_hom` (`FamilyComponents.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `LinearContractionSystem` with `TypesKept`,
`Natural`, `Local`, `Staged`, `Unitary` and `contract` (`ContractionSystem.lean`); `classOf`
(`ClassAlgebra.lean`); `GroupoidOver` with `config`, `toValued`, `series` and `FiniteInEachDegree`
(`ConfigurationGroupoid.lean`); `GroupoidOver.FamPos`, `IsFamMatching`, `FamComplete`, `famMarks`,
`famMarks_image`, `famValue`, `posMap` and `positionsFunctor` (`PlacedFamilies.lean`); `EdgeOn` and
`typesOn` (`SelectedContractions.lean`); `selectionOn`, `selectionOn_marks` and
`algebraSelectionExpectation` (`SelectionLaw.lean`);
`GroupoidOver.seriesLog_coefficientwise_seriesExp` (`ContractionCorrespondence.lean`);
`GroupoidOver.ConnectedInteractions` and `connectedValued` (`Interactions.lean`); `residual`,
`GroupoidOver.famContract`, `Accepted`, `famValue_eq_single` and `famContract_ne_zero`
(`Executions.lean`); `Selection.truncMarks`, `Selection.truncMarks_marks`,
`GroupoidOver.MarkedMatching` with its fields, `ext`, `map_pairs` and `valPairs`, `markedMatchings`,
`markedMatchings_map`, `Matchings`, `posEdge`, `familyGroupoid`, `placedEquiv`, `famPairs`,
`famPairs_injective`, `famPairs_image_placedEquiv`, `famPairs_image`, `isFamMatching_famPairs`,
`famComplete_famPairs`, `famMarks_famPairs`, `famContract_famPairs`, `famResidual_famPairs`,
`Execution`, `executionGroupoid`, `markedExecution` and `markedExecution_weight`
(`SelectionGroupoids.lean`); `MultiplicityOperators.coefficientwise`
(`MultiplicityOperators.lean`); `baseChange`, `baseChange_contract`, `TypesKept.baseChange`,
`Natural.baseChange`, `Local.baseChange`, `Staged.baseChange`, `Unitary.baseChange` and
`classAlgebraRingHom` (`BaseChange.lean`); and `GroupoidOver.baseChange` and
`GroupoidOver.series_baseChange` (`BaseChangeCorrespondence.lean`). The list gives the package
declarations that the code writes; the module's terms also contain others, which are not listed:
instances, fields and constructors that Lean fills in, and declarations in the statements of those
listed or in the definitions that Lean unfolds. No core declaration is used.
-/

namespace Contraction

open Finset CategoryTheory PowerSeries MultiplicityOperators

universe u v

namespace Selection

variable {k Ty : Type*}

section Support

variable [Zero k]

open Classical in
/-- **The selection `σ̄`** of a selection `σ = (m, q)` (Paper II, Theorem 3.15, ALG-022): one mark
on each pair with a nonzero mark, `0` on the others, and the required types `q`. -/
noncomputable def supportMarks (σ : Selection k Ty) : Selection ℕ Ty :=
  ⟨fun e => if σ.marks e = 0 then 0 else 1, σ.required⟩

/-- `σ̄` requires the types that `σ` requires. -/
theorem supportMarks_required (σ : Selection k Ty) : σ.supportMarks.required = σ.required :=
  rfl

/-- `σ̄` has no mark on a pair with the mark `0`. -/
theorem supportMarks_marks_of_eq_zero {σ : Selection k Ty} {e : Sym2 Ty} (h : σ.marks e = 0) :
    σ.supportMarks.marks e = 0 :=
  ite_eq_left h

/-- `σ̄` has one mark on a pair with a nonzero mark. -/
theorem supportMarks_marks_of_ne_zero {σ : Selection k Ty} {e : Sym2 Ty} (h : σ.marks e ≠ 0) :
    σ.supportMarks.marks e = 1 :=
  ite_eq_right h

/-- The marks of `σ̄` are at most `1`. -/
theorem supportMarks_marks_le_one (σ : Selection k Ty) (e : Sym2 Ty) :
    σ.supportMarks.marks e ≤ 1 := by
  by_cases h : σ.marks e = 0
  · rw [supportMarks_marks_of_eq_zero h]
    exact Nat.zero_le 1
  · rw [supportMarks_marks_of_ne_zero h]

/-- A pair with a mark of `σ̄` has a nonzero mark in `σ`. -/
theorem ne_zero_of_one_le_supportMarks {σ : Selection k Ty} {e : Sym2 Ty}
    (h : 1 ≤ σ.supportMarks.marks e) : σ.marks e ≠ 0 := fun h0 => by
  rw [supportMarks_marks_of_eq_zero h0] at h
  exact Nat.not_succ_le_zero 0 h

/-- For marks read along a map that sends only `0` to `0`, such as `k[τ] → k(τ)`, `σ̄` is that of
the marks. -/
theorem supportMarks_comp {k' : Type*} [Zero k'] {f : k → k'} (hf : ∀ a, f a = 0 ↔ a = 0)
    (m : Sym2 Ty → k) (q : Set Ty) :
    (⟨f ∘ m, q⟩ : Selection k' Ty).supportMarks = (⟨m, q⟩ : Selection k Ty).supportMarks := by
  refine Selection.ext (funext fun e => ?_) rfl
  by_cases h : m e = 0
  · rw [supportMarks_marks_of_eq_zero (σ := ⟨f ∘ m, q⟩) (e := e) ((hf (m e)).2 h),
      supportMarks_marks_of_eq_zero (σ := ⟨m, q⟩) (e := e) h]
  · rw [supportMarks_marks_of_ne_zero (σ := ⟨f ∘ m, q⟩) (e := e) fun h' => h ((hf (m e)).1 h'),
      supportMarks_marks_of_ne_zero (σ := ⟨m, q⟩) (e := e) h]

end Support

/-- For marks in `k[τ] = MvPolynomial ι k` read in their field of fractions `k(τ)`, `σ̄` is that of
the marks in `k[τ]`, since the map `k[τ] → k(τ)` is injective. -/
theorem supportMarks_fractionRing {k ι : Type*} [Field k] (m : Sym2 Ty → MvPolynomial ι k)
    (q : Set Ty) :
    (⟨algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) ∘ m, q⟩ :
        Selection (FractionRing (MvPolynomial ι k)) Ty).supportMarks =
      (⟨m, q⟩ : Selection (MvPolynomial ι k) Ty).supportMarks :=
  supportMarks_comp (f := algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)))
    (fun _ => map_eq_zero_iff _ (IsFractionRing.injective _ _)) m q

/-- For marks in `ℕ`, read in a ring of characteristic `0`, `σ̄` is the selection
`(min(m, 1), q)` of Lemma 4.8(5). -/
theorem supportMarks_castMarks (k : Type*) [AddMonoidWithOne k] [CharZero k]
    (σ : Selection ℕ Ty) : (castMarks k σ).supportMarks = σ.truncMarks := by
  refine Selection.ext (funext fun e => ?_) rfl
  rcases Nat.eq_zero_or_pos (σ.marks e) with h | h
  · rw [supportMarks_marks_of_eq_zero (show ((σ.marks e : ℕ) : k) = 0 by rw [h, Nat.cast_zero]),
      truncMarks_marks, h, Nat.zero_min]
  · rw [supportMarks_marks_of_ne_zero (show ((σ.marks e : ℕ) : k) ≠ 0 from
      Nat.cast_ne_zero.2 h.ne'), truncMarks_marks, min_eq_right h]

/-- `σ̄` of `σ̄`, read in a ring of characteristic `0`, is `σ̄`: its marks are `0` and `1`. -/
theorem supportMarks_castMarks_supportMarks (k : Type*) [AddMonoidWithOne k] [CharZero k]
    {R : Type*} [Zero R] (σ : Selection R Ty) :
    (castMarks k σ.supportMarks).supportMarks = σ.supportMarks := by
  rw [supportMarks_castMarks]
  refine Selection.ext (funext fun e => ?_) rfl
  rw [truncMarks_marks]
  exact min_eq_left (supportMarks_marks_le_one σ e)

end Selection

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] {K : LinearContractionSystem k Sym Ty Pos Conf}

/-- For `cp_{B,R} e^{D_B}`, `σ̄` is the selection `(B, R)`, with its marks in `ℕ`: the mark `1` on
the sets of at most two types whose symbol lies in `B`, and the required types `R ∩ 𝕋_B`. -/
theorem supportMarks_selectionOn (B : Set Sym) (R : Set Ty) :
    (K.selectionOn B R).supportMarks = ⟨{e | K.EdgeOn B e}.indicator 1, R ∩ K.typesOn B⟩ := by
  refine Selection.ext (funext fun e => ?_) rfl
  by_cases h : K.EdgeOn B e
  · have h1 : (K.selectionOn B R).marks e ≠ 0 := by
      rw [selectionOn_marks, Set.indicator_of_mem (show e ∈ {e | K.EdgeOn B e} from h),
        Pi.one_apply]
      exact one_ne_zero
    rw [Selection.supportMarks_marks_of_ne_zero h1]
    show 1 = ({e | K.EdgeOn B e}.indicator 1 : Sym2 Ty → ℕ) e
    rw [Set.indicator_of_mem (show e ∈ {e | K.EdgeOn B e} from h), Pi.one_apply]
  · have h0 : (K.selectionOn B R).marks e = 0 := by
      rw [selectionOn_marks, Set.indicator_of_notMem (show e ∉ {e | K.EdgeOn B e} from h)]
    rw [Selection.supportMarks_marks_of_eq_zero h0]
    show 0 = ({e | K.EdgeOn B e}.indicator 1 : Sym2 Ty → ℕ) e
    rw [Set.indicator_of_notMem (show e ∉ {e | K.EdgeOn B e} from h)]

namespace GroupoidOver

variable {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

variable {X} in
/-- A marked matching of a selection whose marks are at most `1` is determined by its pairs: its
marks are `1` on them. -/
theorem MarkedMatching.ext_of_marks_le_one {τ : Selection ℕ Ty} (hτ : ∀ e, τ.marks e ≤ 1)
    {y : Y} {s s' : X.MarkedMatching τ y} (h : s.pairs = s'.pairs) : s = s' := by
  refine MarkedMatching.ext h (funext fun P => ?_)
  by_cases hP : P ∈ s.pairs
  · obtain ⟨h1, h2⟩ := s.marks_mem P hP
    obtain ⟨h1', h2'⟩ := s'.marks_mem P (h ▸ hP)
    have h3 := hτ (X.posEdge y P)
    omega
  · rw [s.marks_eq_zero P hP, s'.marks_eq_zero P (h ▸ hP)]

variable [Infinite Pos]

/-- **The solvable connected interactions** of a selection `σ`: the full subgroupoid of the
connected interactions of `σ` on those whose contraction `C_F/N` is not `0`. For the selection
`(B, R)` it is `Int_{B,R}(X)` (`Accepted`). -/
abbrev SolvableInteractions (σ : Selection k Ty) : Type _ :=
  FullSubgroupoid (X.ConnectedInteractions σ) fun e => X.famContract e.obj e.val.1.pairs ≠ 0

variable {X}

/-- The pairs of the family of the target of a morphism of `E_τ(Fam(X))` are the images of those
of its source. -/
theorem famPairs_of_hom (h2 : K.Natural) {τ : Selection ℕ Ty}
    {a a' : X.familyGroupoid.Matchings h2 τ} (g : a ⟶ a') :
    X.famPairs a'.obj a'.val.pairs =
      (X.famPairs a.obj a.val.pairs).image (Sym2.map (X.posMap g.hom)) := by
  rw [← g.map_val, markedMatchings_map, MarkedMatching.map_pairs, famPairs_image]

/-- The pairs of a marked matching of `σ̄` have nonzero marks in `σ`. -/
theorem famMarks_famPairs_ne_zero {σ : Selection k Ty} {F : IndexedFamily.{u, 0} Y}
    (s : X.familyGroupoid.MarkedMatching σ.supportMarks F) :
    X.famMarks σ.marks F (X.famPairs F s.pairs) ≠ 0 := by
  rw [famMarks_famPairs]
  exact Finset.prod_ne_zero_iff.2 fun P hP =>
    Selection.ne_zero_of_one_le_supportMarks ((s.marks_mem P hP).1.trans (s.marks_mem P hP).2)

variable (X)

/-- **Paper I's execution `Int_σ̄(X)` among the connected interactions of `σ`**, under (C2): an
element `(F, N, c)` of `Int_σ̄(X)` gives the connected interaction `(F, N)` of `σ`, complete for
`q`, whose pairs have nonzero marks, and solvable; a morphism is the same morphism of families. -/
noncomputable def executionToSolvable (h2 : K.Natural) (σ : Selection k Ty) :
    X.Execution h2 σ.supportMarks ⥤ X.SolvableInteractions σ where
  obj a := ⟨Functor.elementsMk _ a.1.obj
      ⟨⟨X.famPairs a.1.obj a.1.val.pairs, fun _ => ()⟩,
        ⟨isFamMatching_famPairs.2 a.1.val.isPosMatching,
          (famComplete_famPairs σ.required).2 a.1.val.posComplete,
          famMarks_famPairs_ne_zero a.1.val⟩, a.2⟩,
    (famContract_famPairs (X := X) a.1.val.pairs).trans_ne a.1.val.solvable⟩
  map g := InducedCategory.homMk ⟨g.hom.hom, Subtype.ext
    (IndexedFamily.MarkedPairs.ext (X.famPairs_of_hom h2 g.hom).symm (funext fun _ => rfl))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The reading of `Int_σ̄(X)` among the solvable connected interactions of `σ` is full and
faithful: a morphism of families that carries the pairs onto the pairs carries the marks, all `1`,
onto the marks. -/
noncomputable def executionToSolvableFullyFaithful (h2 : K.Natural) (σ : Selection k Ty) :
    (X.executionToSolvable h2 σ).FullyFaithful where
  preimage g := InducedCategory.homMk ⟨g.hom.hom,
    MarkedMatching.ext_of_marks_le_one σ.supportMarks_marks_le_one (X.famPairs_injective
      ((X.famPairs_image g.hom.hom _).trans (congrArg IndexedFamily.MarkedPairs.pairs
        (IndexedFamily.PairProperty.val_eq_map_of_hom g.hom)).symm))⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

open Classical in
/-- The marked matching of `σ̄` on the pairs `N` of a solvable connected interaction `(F, N)` of
`σ`: the pairs of `N` in the placed configuration `C_F`, each with one mark. -/
noncomputable def solvableMarkedMatching (σ : Selection k Ty) (e : X.SolvableInteractions σ) :
    X.familyGroupoid.MarkedMatching σ.supportMarks e.1.obj where
  pairs := e.1.val.1.pairs.image (Sym2.map (X.placedEquiv e.1.obj))
  marks P := if P ∈ e.1.val.1.pairs.image (Sym2.map (X.placedEquiv e.1.obj)) then 1 else 0
  isPosMatching := isFamMatching_famPairs.1
    ((congrArg (X.IsFamMatching e.1.obj) (X.famPairs_image_placedEquiv _)).mpr e.1.val.2.1.1)
  posComplete := (famComplete_famPairs σ.required).1
    ((congrArg (X.FamComplete σ.required e.1.obj) (X.famPairs_image_placedEquiv _)).mpr
      e.1.val.2.1.2.1)
  solvable := ((famContract_famPairs (X := X) _).symm.trans
    (congrArg (X.famContract e.1.obj) (X.famPairs_image_placedEquiv _))).trans_ne e.2
  marks_mem P hP := by
    have hm : ∏ P ∈ e.1.val.1.pairs.image (Sym2.map (X.placedEquiv e.1.obj)),
        σ.marks (X.familyGroupoid.posEdge e.1.obj P) ≠ 0 :=
      (famMarks_famPairs σ.marks _).symm.trans_ne
        ((congrArg (X.famMarks σ.marks e.1.obj) (X.famPairs_image_placedEquiv _)).trans_ne
          e.1.val.2.1.2.2)
    rw [ite_eq_left hP,
      Selection.supportMarks_marks_of_ne_zero (Finset.prod_ne_zero_iff.1 hm P hP)]
    exact ⟨le_rfl, le_rfl⟩
  marks_eq_zero _ hP := ite_eq_right hP

/-- The pairs of the family of `solvableMarkedMatching` are those of the interaction. -/
theorem famPairs_solvableMarkedMatching (σ : Selection k Ty) (e : X.SolvableInteractions σ) :
    X.famPairs e.1.obj (X.solvableMarkedMatching σ e).pairs = e.1.val.1.pairs :=
  X.famPairs_image_placedEquiv _

/-- The element of Paper I's execution `Int_σ̄(X)` of a solvable connected interaction of `σ`. -/
noncomputable def solvableExecution (h2 : K.Natural) (σ : Selection k Ty)
    (e : X.SolvableInteractions σ) : X.Execution h2 σ.supportMarks :=
  ⟨Functor.elementsMk _ e.1.obj (X.solvableMarkedMatching σ e),
    (congrArg (IndexedFamily.FamConnected X.positionsFunctor e.1.obj)
      (X.famPairs_solvableMarkedMatching σ e)).mpr e.1.val.2.2⟩

/-- **Every solvable connected interaction `(F, N)` of `σ` comes from Paper I's execution
`Int_σ̄(X)`**: `N` is a solvable matching, complete for `q`, whose pairs have one mark in `σ̄`. -/
noncomputable def solvableExecutionHom (h2 : K.Natural) (σ : Selection k Ty)
    (e : X.SolvableInteractions σ) :
    (X.executionToSolvable h2 σ).obj (X.solvableExecution h2 σ e) ⟶ e :=
  InducedCategory.homMk ⟨𝟙 e.1.obj, Subtype.ext
    ((IndexedFamily.PairProperty.pairSets_map_val _ _ _).trans
      ((IndexedFamily.MarkedPairs.map_id _).trans (IndexedFamily.MarkedPairs.ext
        (X.famPairs_solvableMarkedMatching σ e) (funext fun _ => rfl))))⟩

/-- Every solvable connected interaction of `σ` comes from an element of `Int_σ̄(X)`. -/
instance (h2 : K.Natural) (σ : Selection k Ty) : (X.executionToSolvable h2 σ).EssSurj where
  mem_essImage e := by
    exact ⟨X.solvableExecution h2 σ e,
      ⟨(Groupoid.isoEquivHom _ _).symm (X.solvableExecutionHom h2 σ e)⟩⟩

/-- **Paper I's execution `Int_σ̄(X)` is the groupoid of the solvable connected interactions of
`σ`** (Paper II, Theorem 3.15, ALG-022), under (C2): the reading of `Int_σ̄(X)` among them is an
equivalence of groupoids. -/
noncomputable def executionEquivSolvable (h2 : K.Natural) (σ : Selection k Ty) :
    X.Execution h2 σ.supportMarks ≌ X.SolvableInteractions σ := by
  haveI := (X.executionToSolvableFullyFaithful h2 σ).full
  haveI := (X.executionToSolvableFullyFaithful h2 σ).faithful
  haveI : (X.executionToSolvable h2 σ).IsEquivalence := {}
  exact (X.executionToSolvable h2 σ).asEquivalence

/-- For `cp_{B,R} e^{D_B}`, Paper I's execution of `σ̄ = (B, R)` (`supportMarks_selectionOn`) is
the interaction groupoid `Int_{B,R}(X)` (`Accepted`): `Accepted B R` is by definition
`SolvableInteractions (K.selectionOn B R)`, so this is `executionEquivSolvable` for `(B, R)`. -/
noncomputable def executionEquivAccepted (h2 : K.Natural) (B : Set Sym) (R : Set Ty) :
    X.Execution h2 (K.selectionOn B R).supportMarks ≌ X.Accepted B R :=
  X.executionEquivSolvable h2 (K.selectionOn B R)

/-- **`Int_σ̄(X)` with the weights of `σ`**, under (C2) and (U): Paper I's execution of `σ̄`, over
`R_k` by the residual functor, with the weight `m(N) w(Γ)` and the degree `n(Γ)`. -/
noncomputable def markedExecutionGroupoid (h2 : K.Natural) (hU : K.Unitary)
    (σ : Selection k Ty) : K.GroupoidOver (X.Execution h2 σ.supportMarks) where
  proj := (X.executionGroupoid h2 hU σ.supportMarks).proj
  weight a := X.famMarks σ.marks a.1.obj (X.famPairs a.1.obj a.1.val.pairs) *
    X.toValued.indexedFamilies.weight a.1.obj
  degree a := X.toValued.indexedFamilies.degree a.1.obj
  weight_eq_of_hom g := by
    rw [X.famPairs_of_hom h2 g.hom, famMarks_image,
      X.toValued.indexedFamilies.weight_eq_of_hom g.hom.hom]
  degree_eq_of_hom g := X.toValued.indexedFamilies.degree_eq_of_hom g.hom.hom

/-- The weight of an element of `Int_σ̄(X)` is `m(N) w(Γ) = (∏_{λ ∈ N} m(λ)) ∏_v w(x_v)`. -/
theorem markedExecutionGroupoid_weight (h2 : K.Natural) (hU : K.Unitary) (σ : Selection k Ty)
    (a : X.Execution h2 σ.supportMarks) :
    (X.markedExecutionGroupoid h2 hU σ).weight a =
      (∏ P ∈ a.1.val.pairs, σ.marks (X.familyGroupoid.posEdge a.1.obj P)) *
        ∏ v, X.weight (a.1.obj.member v) := by
  rw [← famMarks_famPairs]
  rfl

/-- The configuration of an element of `Int_σ̄(X)` is its residual. -/
theorem markedExecutionGroupoid_config (h2 : K.Natural) (hU : K.Unitary) (σ : Selection k Ty)
    (a : X.Execution h2 σ.supportMarks) :
    (X.markedExecutionGroupoid h2 hU σ).config a =
      K.residual (X.familyGroupoid.config a.1.obj) a.1.val.valPairs :=
  rfl

/-! ### Equal selections -/

variable {X} in
/-- A marked matching of a selection `τ` is one of every selection equal to `τ`, with the same
pairs and marks. -/
def MarkedMatching.cast {τ τ' : Selection ℕ Ty} (h : τ = τ') {y : Y} (s : X.MarkedMatching τ y) :
    X.MarkedMatching τ' y where
  pairs := s.pairs
  marks := s.marks
  isPosMatching := s.isPosMatching
  posComplete := by
    subst h
    exact s.posComplete
  solvable := s.solvable
  marks_mem := by
    subst h
    exact s.marks_mem
  marks_eq_zero := s.marks_eq_zero

/-- **`Int_τ(X)` is `Int_τ'(X)` when `τ = τ'`**, under (C2): the same families, marked matchings
and morphisms. -/
noncomputable def executionCast (h2 : K.Natural) {τ τ' : Selection ℕ Ty} (h : τ = τ') :
    X.Execution h2 τ ⥤ X.Execution h2 τ' where
  obj a := ⟨Functor.elementsMk _ a.1.obj (a.1.val.cast h), a.2⟩
  map {a a'} g := InducedCategory.homMk ⟨g.hom.hom, by
    have hp := congrArg (fun s : X.familyGroupoid.MarkedMatching τ a'.1.obj => s.pairs)
      g.hom.map_val
    have hm := congrArg (fun s : X.familyGroupoid.MarkedMatching τ a'.1.obj => s.marks)
      g.hom.map_val
    exact MarkedMatching.ext hp hm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The reading of `Int_τ(X)` as `Int_τ'(X)` is full and faithful. -/
noncomputable def executionCastFullyFaithful (h2 : K.Natural) {τ τ' : Selection ℕ Ty}
    (h : τ = τ') : (X.executionCast h2 h).FullyFaithful where
  preimage {a a'} g := InducedCategory.homMk ⟨g.hom.hom, by
    have hp := congrArg (fun s : X.familyGroupoid.MarkedMatching τ' a'.1.obj => s.pairs)
      g.hom.map_val
    have hm := congrArg (fun s : X.familyGroupoid.MarkedMatching τ' a'.1.obj => s.marks)
      g.hom.map_val
    exact MarkedMatching.ext hp hm⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Every element of `Int_τ'(X)` is read from one of `Int_τ(X)`, itself. -/
instance executionCast_essSurj (h2 : K.Natural) {τ τ' : Selection ℕ Ty} (h : τ = τ') :
    (X.executionCast h2 h).EssSurj where
  mem_essImage b := ⟨(X.executionCast h2 h.symm).obj b, ⟨Iso.refl _⟩⟩

/-- `Int_τ(X)` and `Int_τ'(X)` for `τ = τ'`, by an equivalence of groupoids. -/
noncomputable def executionCastEquiv (h2 : K.Natural) {τ τ' : Selection ℕ Ty} (h : τ = τ') :
    X.Execution h2 τ ≌ X.Execution h2 τ' := by
  haveI := (X.executionCastFullyFaithful h2 h).full
  haveI := (X.executionCastFullyFaithful h2 h).faithful
  haveI : (X.executionCast h2 h).IsEquivalence := {}
  exact (X.executionCast h2 h).asEquivalence

variable [CharZero k]

/-- Under (C1), (C4) and (U), a matching of a family has a nonzero value exactly when it is
solvable, its contraction not `0`. -/
theorem famValue_ne_zero_iff (h1 : K.TypesKept) (h4 : K.Staged) (hU : K.Unitary)
    {F : IndexedFamily Y} {N : Finset (Sym2 (X.FamPos F))} (hN : X.IsFamMatching F N) :
    X.famValue F N ≠ 0 ↔ X.famContract F N ≠ 0 :=
  ⟨X.famContract_ne_zero h1 h4 hN, fun h => by
    rw [X.famValue_eq_single h1 h4 hU hN h]
    exact MonoidAlgebra.single_ne_zero.2 one_ne_zero⟩

/-- Under (C1), (C2), (C4) and (U), the value of the connected interaction of an element of
`Int_σ̄(X)` is the class of its residual. -/
theorem connectedValued_value_executionToSolvable (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (hU : K.Unitary) (σ : Selection k Ty) (a : X.Execution h2 σ.supportMarks) :
    (X.connectedValued h1 h2 σ).value ((X.executionToSolvable h2 σ).obj a).1 =
      MonoidAlgebra.single
        (K.classOf (K.residual (X.familyGroupoid.config a.1.obj) a.1.val.valPairs)) 1 := by
  change X.famValue a.1.obj (X.famPairs a.1.obj a.1.val.pairs) = _
  rw [X.famValue_eq_single h1 h4 hU (isFamMatching_famPairs.2 a.1.val.isPosMatching)
    ((famContract_famPairs (X := X) a.1.val.pairs).trans_ne a.1.val.solvable),
    famResidual_famPairs]

/-- **Theorem 3.15** (ALG-022), *Contraction correspondence*, **under (C4) and (U)**: for a linear
contraction system with (C1)–(C4) and (U), infinitely many positions, over a field of
characteristic `0`, a selection `σ = (m, q)` with marks in the field and a groupoid `X` over `R_k`
with finite hom-sets, degrees at least `1` and finitely many classes in each degree,
`log cp_q e^{D_m} e^{μ(X)} = ∑_{[Γ]} m(N) w(Γ)/|Aut Γ| z^{n(Γ)} res(Γ)`, summed over the classes of
Paper I's execution `Int_σ̄(X)`, which are the classes of nonzero value (`executionEquivSolvable`,
`famValue_ne_zero_iff`), with the classes of the residuals as values
(`connectedValued_value_executionToSolvable`). -/
theorem series_markedExecutionGroupoid (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (h4 : K.Staged) (hU : K.Unitary) (σ : Selection k Ty) [∀ y y' : Y, Finite (y ⟶ y')]
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    (X.markedExecutionGroupoid h2 hU σ).series =
      seriesLog (coefficientwise (K.algebraSelectionExpectation σ) (seriesExp X.series)) := by
  have hI : ∀ e, (X.connectedValued h1 h2 σ).algebraTerm e ≠ 0 →
      ∃ a, Nonempty ((X.executionToSolvable h2 σ ⋙ FullSubgroupoid.incl _ _).obj a ⟶ e) :=
    fun e he => by
      have hv : (X.connectedValued h1 h2 σ).value e ≠ 0 := fun h0 =>
        he (by rw [ValuedGroupoid.algebraTerm, h0, smul_zero])
      exact ⟨X.solvableExecution h2 σ ⟨e, X.famContract_ne_zero h1 h4 e.val.2.1.1 hv⟩,
        ⟨(X.solvableExecutionHom h2 σ ⟨e, X.famContract_ne_zero h1 h4 e.val.2.1.1 hv⟩).hom⟩⟩
  rw [X.seriesLog_coefficientwise_seriesExp h1 h2 h3 σ hn hX,
    ValuedGroupoid.algebraSeries_eq_of_fullyFaithful_of_term
      (ValuedGroupoid.keeps_comap (X.connectedValued h1 h2 σ)
        (X.executionToSolvable h2 σ ⋙ FullSubgroupoid.incl _ _))
      ((X.executionToSolvableFullyFaithful h2 σ).comp (FullSubgroupoid.fullyFaithfulIncl _ _))
      hI]
  exact (ValuedGroupoid.algebraSeries_eq_series
    (X := (X.markedExecutionGroupoid h2 hU σ).toValued)
    (X' := (X.connectedValued h1 h2 σ).comap
      (X.executionToSolvable h2 σ ⋙ FullSubgroupoid.incl _ _))
    (fun _ => rfl) (fun _ => rfl)
    fun a => X.connectedValued_value_executionToSolvable h1 h2 h4 hU σ a).symm

/-- **The sum of Theorem 3.15 for marks in `ℕ` is that of Lemma 4.8(5)**, under (C2) and (U): for
a selection `σ` with marks in `ℕ`, read in `k`, `σ̄` is the selection `(min(m, 1), q)` of
Lemma 4.8(5) (`Selection.supportMarks_castMarks`), and the two valued groupoids on `Int_σ̄(X)` have
the same weights `(∏_{λ ∈ N} m(λ)) w(Γ)`, degrees and values, so the same series. No finiteness is
asked. -/
theorem series_markedExecutionGroupoid_castMarks (h2 : K.Natural) (hU : K.Unitary)
    (σ : Selection ℕ Ty) :
    (X.markedExecutionGroupoid h2 hU (Selection.castMarks k σ)).series =
      (X.markedExecution h2 hU σ).series :=
  (ValuedGroupoid.series_eq_of_fullyFaithful
    (X := (X.markedExecutionGroupoid h2 hU (Selection.castMarks k σ)).toValued)
    (X' := X.markedExecution h2 hU σ)
    (G := X.executionCast h2 (Selection.supportMarks_castMarks k σ))
    ⟨fun a => (X.markedExecution_weight h2 hU σ _).trans
        (X.markedExecutionGroupoid_weight h2 hU _ a).symm,
      fun _ => rfl, fun _ => rfl⟩
    (X.executionCastFullyFaithful h2 _)).symm

end GroupoidOver

/-! ## Marks in a field that contains `k` -/

section BaseChange

variable {L : Type*} [Field L] [Algebra k L]

/-- A matching contracts to `0` in the base change `𝕂_L` exactly when it does in `𝕂`. -/
theorem baseChange_contract_eq_zero_iff (C : Conf) (N : Finset (Sym2 Pos)) :
    (K.baseChange L).contract C N = 0 ↔ K.contract C N = 0 := by
  rw [baseChange_contract]
  constructor
  · intro h
    ext D
    have hD := DFunLike.congr_fun h D
    rw [Finsupp.mapRange_apply] at hD
    exact (map_eq_zero_iff (algebraMap k L) (algebraMap k L).injective).1 hD
  · intro h
    rw [h, Finsupp.mapRange_zero]

namespace GroupoidOver

variable {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y) [Infinite Pos]

variable {X} (L) in
/-- A marked matching of a family of `X` is one of `X` read in `L`, with the same pairs and
marks: a matching solvable in `𝕂` is solvable in `𝕂_L`. -/
def MarkedMatching.baseChange {τ : Selection ℕ Ty} {F : IndexedFamily.{u, 0} Y}
    (s : X.familyGroupoid.MarkedMatching τ F) :
    (X.baseChange L).familyGroupoid.MarkedMatching τ F where
  pairs := s.pairs
  marks := s.marks
  isPosMatching := s.isPosMatching
  posComplete := s.posComplete
  solvable h := s.solvable ((baseChange_contract_eq_zero_iff _ _).1 h)
  marks_mem := s.marks_mem
  marks_eq_zero := s.marks_eq_zero

variable {X} in
/-- A marked matching of a family of `X` read in `L` is one of `X`, with the same pairs and
marks. -/
def MarkedMatching.ofBaseChange {τ : Selection ℕ Ty} {F : IndexedFamily.{u, 0} Y}
    (s : (X.baseChange L).familyGroupoid.MarkedMatching τ F) :
    X.familyGroupoid.MarkedMatching τ F where
  pairs := s.pairs
  marks := s.marks
  isPosMatching := s.isPosMatching
  posComplete := s.posComplete
  solvable h := s.solvable ((baseChange_contract_eq_zero_iff _ _).2 h)
  marks_mem := s.marks_mem
  marks_eq_zero := s.marks_eq_zero

variable (L)

/-- Paper I's execution `Int_τ(X)`, under (C2), goes to that of `X` read in `L`: the same
families, marked matchings and morphisms. -/
noncomputable def executionBaseChange (h2 : K.Natural) (τ : Selection ℕ Ty) :
    X.Execution h2 τ ⥤ (X.baseChange L).Execution h2.baseChange τ where
  obj a := ⟨Functor.elementsMk _ a.1.obj (a.1.val.baseChange L), a.2⟩
  map {a a'} g := InducedCategory.homMk ⟨g.hom.hom, by
    have hp := congrArg (fun s : X.familyGroupoid.MarkedMatching τ a'.1.obj => s.pairs)
      g.hom.map_val
    have hm := congrArg (fun s : X.familyGroupoid.MarkedMatching τ a'.1.obj => s.marks)
      g.hom.map_val
    exact MarkedMatching.ext hp hm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The reading of `Int_τ(X)` in `L` is full and faithful. -/
noncomputable def executionBaseChangeFullyFaithful (h2 : K.Natural) (τ : Selection ℕ Ty) :
    (X.executionBaseChange L h2 τ).FullyFaithful where
  preimage {a a'} g := InducedCategory.homMk ⟨g.hom.hom, by
    have hp := congrArg
      (fun s : (X.baseChange L).familyGroupoid.MarkedMatching τ a'.1.obj => s.pairs) g.hom.map_val
    have hm := congrArg
      (fun s : (X.baseChange L).familyGroupoid.MarkedMatching τ a'.1.obj => s.marks) g.hom.map_val
    exact MarkedMatching.ext hp hm⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Every element of the execution of `X` read in `L` comes from one of `Int_τ(X)`. -/
instance (h2 : K.Natural) (τ : Selection ℕ Ty) : (X.executionBaseChange L h2 τ).EssSurj where
  mem_essImage b :=
    ⟨⟨Functor.elementsMk _ b.1.obj (MarkedMatching.ofBaseChange b.1.val), b.2⟩, ⟨Iso.refl _⟩⟩

/-- **Paper I's execution of `X` read in `L` is `Int_τ(X)`**, under (C2), by an equivalence of
groupoids. -/
noncomputable def executionBaseChangeEquiv (h2 : K.Natural) (τ : Selection ℕ Ty) :
    X.Execution h2 τ ≌ (X.baseChange L).Execution h2.baseChange τ := by
  haveI := (X.executionBaseChangeFullyFaithful L h2 τ).full
  haveI := (X.executionBaseChangeFullyFaithful L h2 τ).faithful
  haveI : (X.executionBaseChange L h2 τ).IsEquivalence := {}
  exact (X.executionBaseChange L h2 τ).asEquivalence

/-- **For marks in `L`, `Int_σ̄(X)` is the groupoid of the solvable connected interactions of
`X` read in `L`** (Paper II, Theorem 3.15, ALG-022), under (C2). -/
noncomputable def executionEquivSolvableBaseChange (h2 : K.Natural) (σ : Selection L Ty) :
    X.Execution h2 σ.supportMarks ≌ (X.baseChange L).SolvableInteractions σ :=
  (X.executionBaseChangeEquiv L h2 σ.supportMarks).trans
    ((X.baseChange L).executionEquivSolvable h2.baseChange σ)

variable [CharZero L]

/-- **Theorem 3.15** (ALG-022), *Contraction correspondence*, **under (C4) and (U), for marks in a
field `L` that contains `k`**: for a linear contraction system with (C1)–(C4) and (U) and
infinitely many positions, `L` of characteristic `0`, a selection `σ = (m, q)` with marks in `L`
and a groupoid `X` over `R_k` with finite hom-sets, weights in `k`, degrees at least `1` and
finitely many classes in each degree, `log cp_q e^{D_m} e^{μ(X)}`, with `μ(X)` read in `L`, is the
sum over the classes of Paper I's execution of `X` read in `L`, which is `Int_σ̄(X)`
(`executionBaseChangeEquiv`), with the weights `m(N) w(Γ)` and the residuals. -/
theorem series_markedExecutionGroupoid_baseChange (h1 : K.TypesKept) (h2 : K.Natural)
    (h3 : K.Local) (h4 : K.Staged) (hU : K.Unitary) (σ : Selection L Ty)
    [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    ((X.baseChange L).markedExecutionGroupoid h2.baseChange hU.baseChange σ).series =
      seriesLog (coefficientwise ((K.baseChange L).algebraSelectionExpectation σ)
        (seriesExp (PowerSeries.map (K.classAlgebraRingHom L) X.series))) := by
  rw [← X.series_baseChange L hX]
  exact (X.baseChange L).series_markedExecutionGroupoid h1.baseChange h2.baseChange
    h3.baseChange h4.baseChange hU.baseChange σ hn hX

end GroupoidOver

end BaseChange

end LinearContractionSystem

end Contraction
