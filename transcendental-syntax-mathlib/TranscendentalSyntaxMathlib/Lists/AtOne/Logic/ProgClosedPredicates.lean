import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.DisjointInterfaces
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceScalars
import TranscendentalSyntaxMathlib.Types.Par

/-!
# Closed predicates, scalars and adjoints for the paper's own `Prog`

Paper III (Logic) at main 34894def, for the paper's own `Prog` (`InterfaceProg Sym`, the
interfaces in an infinite set `Sym` of symbols), at every focus `q` on its scalars: Lemma 3.9
(LOG-017, polars), Lemma 3.10 (LOG-018, transfer), Proposition 3.11 (LOG-019, tensor and par of
closed predicates), Proposition 3.14(5) (LOG-022, fatal scalars), Proposition 3.15 (LOG-023,
absorbed scalars on `I`) and Theorem 4.2 (LOG-029, adjoints). Each is one theorem, collected from
the theorems of `Types/` for a monoidal category with a focus on its scalars, with this category
as the instance. Like Paper III from Definition 2.7 on, they assume that `Sym` is infinite, which
the monoidal structure of `InterfaceProg Sym` needs.

* `InterfaceProg.polars` (Lemma 3.9) and `InterfaceProg.transfer` (Lemma 3.10), from
  `TranscendentalSyntaxMathlib.Types.Polars`.
* `InterfaceProg.closedTensorPar` (Proposition 3.11), from
  `TranscendentalSyntaxMathlib.Types.Tensor` and `TranscendentalSyntaxMathlib.Types.Par`. By
  Definition 2.7 the tensor of interfaces with no common symbol is their union, and interfaces that
  share symbols are replaced by relabelled copies. On interfaces with pairwise no common symbol,
  item 2 holds as equalities, along `(R ⊗ S) ⊗ Q = R ⊗ (S ⊗ Q)`, `R ⊗ S = S ⊗ R` and `R ⊗ I = R`
  (`InterfaceProg.tensorObj_assoc_of_disjoint`, `InterfaceProg.tensorObj_comm_of_disjoint`,
  `InterfaceProg.tensorObj_tensorUnit`), as the associator, the symmetry and the right unitor are
  identities there (`InterfaceProg.associator_hom_eq_eqToHom`,
  `InterfaceProg.braiding_hom_eq_eqToHom`, `InterfaceProg.rightUnitor_hom_eq_eqToHom`); on all
  interfaces it holds along the associator, the symmetry and the right unitor, which carry the
  relabellings. Item 4 holds for all predicates, closed or not.
* `InterfaceProg.fatalScalars` (Proposition 3.14(5)), from `Focus.tfae_of_absorbing`, as `s_∞`
  absorbs on both sides (`InterfaceProg.comp_scalarInfinity` and
  `InterfaceProg.scalarInfinity_comp`, from
  `TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceScalars`, Lemma 2.14(1) and (2),
  LOG-013).
* `InterfaceProg.absorbedScalars` (Proposition 3.15), from
  `TranscendentalSyntaxMathlib.Types.Scalars`, as the scalars commute and are zero-sum-free
  (`InterfaceProg.comp_comm`, `InterfaceProg.comp_eq_id_iff`, Lemma 2.14).
* `InterfaceProg.adjoints` (Theorem 4.2), from `TranscendentalSyntaxMathlib.Types.Types`: `L(R)`
  and `G(R)` are interval types exactly when `q` rejects `s_∞`
  (`InterfaceProg.isInterval_allTests_iff`, `InterfaceProg.isInterval_allPoints_iff`, with the
  point and the test `0` of `R`, `InterfaceProg.zeroPoint` and `InterfaceProg.zeroTest`); then
  `false` is closed on the points and on the tests of every interface
  (`InterfaceProg.isClosed_empty_of_not`, the direction of Proposition 3.19(1) that Theorem 4.2
  uses), which gives the adjunctions on interval and on tight types
  (`InterfaceProg.intervalAllTestsAdjunction`, `InterfaceProg.intervalAllPointsAdjunction`,
  `InterfaceProg.tightAllTestsAdjunction`, `InterfaceProg.tightAllPointsAdjunction`); and
  `L' = L` and `G' = G` exactly then (`InterfaceProg.closedAllTests_eq_allTests_iff`,
  `InterfaceProg.closedAllPoints_eq_allPoints_iff`).

Package declarations used: `InterfaceProg.associator_hom_eq_eqToHom`,
`InterfaceProg.braiding_hom_eq_eqToHom`, `InterfaceProg.rightUnitor_hom_eq_eqToHom`,
`InterfaceProg.tensorObj_assoc_of_disjoint`, `InterfaceProg.tensorObj_comm_of_disjoint`,
`InterfaceProg.tensorObj_tensorUnit` (from `Lists/AtOne/Prog/DisjointInterfaces.lean`);
`InterfaceProg.comp_comm`, `InterfaceProg.comp_eq_id_iff`, `InterfaceProg.comp_scalarInfinity`,
`InterfaceProg.scalarInfinity`, `InterfaceProg.scalarInfinity_comp`, `InterfaceProg.zeroPoint`,
`InterfaceProg.zeroTest` (from `Lists/AtOne/Prog/InterfaceScalars.lean`); the field
`Interface.symbols`, `InterfaceProg` (from `Lists/AtOne/Prog/Interfaces.lean`);
`Logic.Focus.par_iInter_left`, `Logic.Focus.par_iInter_right`, `Logic.Focus.par_mono` (from
`Types/Par.lean`); `Logic.Focus`, `Logic.Focus.ClosedPredicates`, `Logic.Focus.IsClosed`,
`Logic.Focus.IsTestClosed`, `Logic.Focus.Orthogonal`, `Logic.Focus.closedEquiv`,
`Logic.Focus.closure`, `Logic.Focus.closure_eq_testPolar`, `Logic.Focus.closure_iUnion_closure`,
`Logic.Focus.closure_subset_iff`, `Logic.Focus.extent_bot`, `Logic.Focus.extent_iInf`,
`Logic.Focus.extent_iSup`, `Logic.Focus.extent_top`, `Logic.Focus.isClosed_closure`,
`Logic.Focus.isClosed_iff_exists`, `Logic.Focus.isClosed_testPolar`, `Logic.Focus.mapsTo_closure`,
`Logic.Focus.mapsTo_testClosure`, `Logic.Focus.mapsTo_testPolar_iff`,
`Logic.Focus.mapsTo_testPolar_iff_closure`, `Logic.Focus.mapsTo_testPolar_iff_testClosure`,
`Logic.Focus.mem_testPolar`, `Logic.Focus.orthogonal_comp_iff`, `Logic.Focus.polar`,
`Logic.Focus.polarEquiv`, `Logic.Focus.polar_anti`, `Logic.Focus.polar_closure`,
`Logic.Focus.polar_closure_iUnion`, `Logic.Focus.polar_iInter`, `Logic.Focus.polar_iUnion`,
`Logic.Focus.subset_closure`, `Logic.Focus.subset_testPolar_iff`, `Logic.Focus.testClosure`,
`Logic.Focus.testPolar` (from `Types/Polars.lean`); `Logic.Focus.ClosedUnderSums`,
`Logic.Focus.SatisfiesU0`, `Logic.Focus.absorbed`, `Logic.Focus.absorbed_eq_accepted_iff`,
`Logic.Focus.absorbed_of_closed_under_sums`, `Logic.Focus.accepted`,
`Logic.Focus.closure_singleton_id`, `Logic.Focus.fatal`, `Logic.Focus.id_mem_polar_sums_iff`,
`Logic.Focus.isClosed_absorbed`, `Logic.Focus.isClosed_accepted`,
`Logic.Focus.isTestClosed_absorbed`, `Logic.Focus.isTestClosed_accepted`,
`Logic.Focus.mapsTo_absorbed_absorbed_iff`, `Logic.Focus.mapsTo_absorbed_accepted_iff`,
`Logic.Focus.mapsTo_accepted_absorbed_iff`, `Logic.Focus.mapsTo_accepted_accepted_iff`,
`Logic.Focus.polar_absorbed_of_comm`, `Logic.Focus.polar_accepted`,
`Logic.Focus.polar_singleton_id`, `Logic.Focus.polar_sums_eq_empty`, `Logic.Focus.sums`,
`Logic.Focus.testClosure_singleton_id`, `Logic.Focus.testPolar_absorbed`,
`Logic.Focus.testPolar_accepted_of_comm`, `Logic.Focus.tfae_of_absorbing` (from
`Types/Scalars.lean`); `Logic.Focus.closure_pointSums_closure_left`,
`Logic.Focus.closure_pointSums_closure_right`, `Logic.Focus.image_tensor_associator`,
`Logic.Focus.image_tensor_braiding`, `Logic.Focus.image_tensor_rightUnitor`, `Logic.Focus.par`,
`Logic.Focus.polar_par`, `Logic.Focus.polar_pointSums_closure_left`,
`Logic.Focus.polar_pointSums_closure_right`, `Logic.Focus.tensor`,
`Logic.Focus.tensor_closure_iUnion_left`, `Logic.Focus.tensor_closure_iUnion_right`,
`Logic.Focus.tensor_mono`, `Logic.Focus.testPar`, `Logic.Focus.testTensor`, `Logic.pointSums` (from
`Types/Tensor.lean`); `Logic.IntervalType`, `Logic.IntervalType.allPointsAdjunction`,
`Logic.IntervalType.allTestsAdjunction`, `Logic.IntervalType.closedAllPointsAdjunction`,
`Logic.IntervalType.closedAllTestsAdjunction`, `Logic.IntervalType.forget`,
`Logic.IntervalType.forget_preservesColimits`, `Logic.IntervalType.forget_preservesLimits`,
`Logic.SlackType`, the field `Logic.SlackType.Hom.hom`, `Logic.SlackType.IsInterval`,
`Logic.SlackType.IsMap`, `Logic.SlackType.IsTight`, `Logic.SlackType.allPoints`,
`Logic.SlackType.allPointsAdjunction`, `Logic.SlackType.allPointsFunctor`,
`Logic.SlackType.allPoints_isInterval_iff`, `Logic.SlackType.allPoints_isInterval_iff_of_absorbing`,
`Logic.SlackType.allTests`, `Logic.SlackType.allTestsAdjunction`, `Logic.SlackType.allTestsFunctor`,
`Logic.SlackType.allTests_isInterval_iff`, `Logic.SlackType.allTests_isInterval_iff_of_absorbing`,
`Logic.SlackType.closedAllPoints`, `Logic.SlackType.closedAllPoints_eq_allPoints_iff`,
`Logic.SlackType.closedAllTests`, `Logic.SlackType.closedAllTests_eq_allTests_iff`,
`Logic.SlackType.forget`, `Logic.SlackType.forget_preservesColimits`,
`Logic.SlackType.forget_preservesLimits`, the field `Logic.SlackType.interface`,
`Logic.SlackType.isMap_allPoints`, `Logic.SlackType.isMap_allTests`,
`Logic.SlackType.isMap_closedAllPoints`, `Logic.SlackType.isMap_closedAllTests`,
`Logic.SlackType.isTight_allPoints`, `Logic.SlackType.isTight_allTests`,
`Logic.SlackType.isTight_closedAllPoints`, `Logic.SlackType.isTight_closedAllTests`,
`Logic.TightType`, `Logic.TightType.allPointsAdjunction`, `Logic.TightType.allTestsAdjunction`,
`Logic.TightType.closedAllPointsAdjunction`, `Logic.TightType.closedAllTestsAdjunction`,
`Logic.TightType.forget`, `Logic.TightType.forget_preservesColimits`,
`Logic.TightType.forget_preservesLimits` (from `Types/Types.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne.InterfaceProg

open CategoryTheory MonoidalCategory Set Contraction.Logic Contraction.Logic.SlackType

universe w w' u

variable {Sym : Type u} [Infinite Sym] (q : Focus (𝟙_ (InterfaceProg Sym)) (𝟙_ (InterfaceProg Sym)))

/-! ## Section 3: closed predicates -/

/-- **Lemma 3.9 for the paper's own `Prog`** (Paper III at main 34894def, LOG-017), at every focus
on its scalars, for predicates `U`, `U'` on the points and `X` on the tests of an interface `R`:
(1) `U ≤ pol(X)` exactly when `X ≤ pol(U)`; (2) the polar reverses the order, `U ≤ cl(U)` and
`pol(cl(U)) = pol(U)`; (3) the closed predicates are the polars `pol(X)`, and `cl(U)` is the least
closed predicate above `U`; (4) the closed predicates on the points of `R` are the complete
lattice `C(R)` (`Focus.closedEquiv`), whose meet is the pointwise "and", whose join is
`⋁ᵢ Uᵢ = cl(Uᵢ for some i)`, with `⋁ᵢ cl(Eᵢ) = cl(Eᵢ for some i)`, whose top is `true` and whose
bottom is `cl(false)`; the polar of "`Uᵢ` for some `i`" is `⋀ᵢ pol(Uᵢ)`; `pol` is an
order-reversing bijection from `C(R)` onto the closed predicates on the tests, with the inverse
`pol` (`Focus.polarEquiv`), and it exchanges `⋁` and `⋀`. -/
theorem polars (R : InterfaceProg Sym) :
    (∀ (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R)) (X : Set (R ⟶ 𝟙_ (InterfaceProg Sym))),
      U ⊆ q.testPolar X ↔ X ⊆ q.polar U) ∧
    (∀ U U' : Set (𝟙_ (InterfaceProg Sym) ⟶ R), U ⊆ U' → q.polar U' ⊆ q.polar U) ∧
    (∀ U : Set (𝟙_ (InterfaceProg Sym) ⟶ R),
      U ⊆ q.closure U ∧ q.polar (q.closure U) = q.polar U) ∧
    (∀ U : Set (𝟙_ (InterfaceProg Sym) ⟶ R),
      q.IsClosed U ↔ ∃ X : Set (R ⟶ 𝟙_ (InterfaceProg Sym)), q.testPolar X = U) ∧
    (∀ U V : Set (𝟙_ (InterfaceProg Sym) ⟶ R),
      q.IsClosed (q.closure U) ∧ (q.IsClosed V → (q.closure U ⊆ V ↔ U ⊆ V))) ∧
    (∀ U : {U : Set (𝟙_ (InterfaceProg Sym) ⟶ R) // q.IsClosed U},
      (q.closedEquiv R U).extent = U.1) ∧
    (∀ (ι : Sort w) (c : ι → q.ClosedPredicates R),
      (⨅ i, c i).extent = ⋂ i, (c i).extent ∧
        (⨆ i, c i).extent = q.closure (⋃ i, (c i).extent)) ∧
    (∀ (ι : Sort w) (E : ι → Set (𝟙_ (InterfaceProg Sym) ⟶ R)),
      q.closure (⋃ i, q.closure (E i)) = q.closure (⋃ i, E i)) ∧
    (⊤ : q.ClosedPredicates R).extent = univ ∧
    (⊥ : q.ClosedPredicates R).extent = q.closure ∅ ∧
    (∀ (ι : Sort w) (U : ι → Set (𝟙_ (InterfaceProg Sym) ⟶ R)),
      q.polar (⋃ i, U i) = ⋂ i, q.polar (U i)) ∧
    (∀ U : {U : Set (𝟙_ (InterfaceProg Sym) ⟶ R) // q.IsClosed U},
      (OrderDual.ofDual (q.polarEquiv R U)).1 = q.polar U.1) ∧
    (∀ X : {X : Set (R ⟶ 𝟙_ (InterfaceProg Sym)) // q.IsTestClosed X}ᵒᵈ,
      ((q.polarEquiv R).symm X).1 = q.testPolar (OrderDual.ofDual X).1) ∧
    (∀ (ι : Sort w) (U : ι → Set (𝟙_ (InterfaceProg Sym) ⟶ R)),
      q.polar (q.closure (⋃ i, U i)) = ⋂ i, q.polar (U i)) ∧
    ∀ (ι : Sort w) (U : ι → Set (𝟙_ (InterfaceProg Sym) ⟶ R)), (∀ i, q.IsClosed (U i)) →
      q.polar (⋂ i, U i) = q.testClosure (⋃ i, q.polar (U i)) :=
  ⟨fun _ _ => q.subset_testPolar_iff, fun _ _ h => q.polar_anti h,
    fun U => ⟨q.subset_closure U, q.polar_closure U⟩, fun _ => q.isClosed_iff_exists,
    fun U _ => ⟨q.isClosed_closure U, fun hV => q.closure_subset_iff hV⟩,
    fun _ => rfl, fun _ c => ⟨q.extent_iInf c, q.extent_iSup c⟩,
    fun _ E => q.closure_iUnion_closure E, q.extent_top, q.extent_bot,
    fun _ U => q.polar_iUnion U, fun _ => rfl, fun _ => rfl,
    fun _ U => q.polar_closure_iUnion U, fun _ _ hU => q.polar_iInter hU⟩

/-- **Lemma 3.10 for the paper's own `Prog`** (Paper III at main 34894def, LOG-018), at every
focus on its scalars, for a morphism `f : R → S`: `y ∘ (f ∘ u) = (y ∘ f) ∘ u`, so `f ∘ u ⊥ y`
exactly when `u ⊥ y ∘ f`; for predicates `U` on the points of `R` and `Y` on the tests of `S`,
(T) `f ∘ U ≤ pol(Y)` exactly when `Y ∘ f ≤ pol(U)`, and (T′) exactly when `f ∘ cl(U) ≤ pol(Y)`,
and exactly when `cl(Y) ∘ f ≤ pol(U)`; so if `V` is closed and `f ∘ U ≤ V`, then
`f ∘ cl(U) ≤ V`, and if `X` is closed and `Y ∘ f ≤ X`, then `cl(Y) ∘ f ≤ X`. -/
theorem transfer {R S : InterfaceProg Sym} (f : R ⟶ S) :
    (∀ (u : 𝟙_ (InterfaceProg Sym) ⟶ R) (y : S ⟶ 𝟙_ (InterfaceProg Sym)),
      (u ≫ f) ≫ y = u ≫ f ≫ y ∧ (q.Orthogonal (u ≫ f) y ↔ q.Orthogonal u (f ≫ y))) ∧
    (∀ (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R)) (Y : Set (S ⟶ 𝟙_ (InterfaceProg Sym))),
      (MapsTo (· ≫ f) U (q.testPolar Y) ↔ MapsTo (f ≫ ·) Y (q.polar U)) ∧
      (MapsTo (· ≫ f) U (q.testPolar Y) ↔ MapsTo (· ≫ f) (q.closure U) (q.testPolar Y)) ∧
      (MapsTo (· ≫ f) U (q.testPolar Y) ↔ MapsTo (f ≫ ·) (q.testClosure Y) (q.polar U))) ∧
    (∀ (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R)) (V : Set (𝟙_ (InterfaceProg Sym) ⟶ S)),
      q.IsClosed V → MapsTo (· ≫ f) U V → MapsTo (· ≫ f) (q.closure U) V) ∧
    ∀ (X : Set (R ⟶ 𝟙_ (InterfaceProg Sym))) (Y : Set (S ⟶ 𝟙_ (InterfaceProg Sym))),
      q.IsTestClosed X → MapsTo (f ≫ ·) Y X → MapsTo (f ≫ ·) (q.testClosure Y) X :=
  ⟨fun _ _ => ⟨Category.assoc _ _ _, q.orthogonal_comp_iff f⟩,
    fun _ _ => ⟨q.mapsTo_testPolar_iff f, q.mapsTo_testPolar_iff_closure f,
      q.mapsTo_testPolar_iff_testClosure f⟩,
    fun _ _ hV h => q.mapsTo_closure f hV h, fun _ _ hX h => q.mapsTo_testClosure f hX h⟩

/-- **Proposition 3.11 for the paper's own `Prog`** (Paper III at main 34894def, LOG-019), at
every focus on its scalars, for predicates on the points of interfaces: (1) stability,
`pol(E + F) = pol(cl(E) + F) = pol(E + cl(F))`; (2) on interfaces with pairwise no common symbol,
the equalities `(U ⊗ V) ⊗ W = U ⊗ (V ⊗ W)` and `U ⊗ V = V ⊗ U` along the identities of these
interfaces (`tensorObj_assoc_of_disjoint`, `tensorObj_comm_of_disjoint`), with
`(U ⊗ V) ⊗ W = cl((U + V) + W)` and `U ⊗ (V ⊗ W) = cl(U + (V + W))`; for any interfaces, where
the paper relabels copies, the same along the associator and the symmetry; on the points of `I`,
`pol(q) = cl{ζ}`, closed, is a unit: `U ⊗ pol(q) = U` for closed `U`, along `R ⊗ I = R`
(`tensorObj_tensorUnit`), the right unitor; (3) the tensor preserves all joins in each argument,
the empty join included, the par all meets of closed predicates in each argument, the empty meet
included, and both are monotone; (4) `pol(U ⊗ V) = pol(U) ⅋ pol(V)` and
`pol(U ⅋ V) = pol(U) ⊗ pol(V)`, for all `U` and `V`, closed or not, the first by (1). -/
theorem closedTensorPar :
    (∀ (R S : InterfaceProg Sym) (E : Set (𝟙_ (InterfaceProg Sym) ⟶ R))
        (F : Set (𝟙_ (InterfaceProg Sym) ⟶ S)),
      q.polar (pointSums (q.closure E) F) = q.polar (pointSums E F) ∧
        q.polar (pointSums E (q.closure F)) = q.polar (pointSums E F)) ∧
    (∀ (R S Q : InterfaceProg Sym) (hRS : Disjoint R.symbols S.symbols)
        (hRQ : Disjoint R.symbols Q.symbols) (hSQ : Disjoint S.symbols Q.symbols)
        (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R)) (V : Set (𝟙_ (InterfaceProg Sym) ⟶ S))
        (W : Set (𝟙_ (InterfaceProg Sym) ⟶ Q)),
      (· ≫ eqToHom (tensorObj_assoc_of_disjoint hRS hRQ hSQ)) '' q.tensor (q.tensor U V) W =
        q.tensor U (q.tensor V W)) ∧
    (∀ (R S : InterfaceProg Sym) (h : Disjoint R.symbols S.symbols)
        (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R)) (V : Set (𝟙_ (InterfaceProg Sym) ⟶ S)),
      (· ≫ eqToHom (tensorObj_comm_of_disjoint h)) '' q.tensor U V = q.tensor V U) ∧
    (∀ (R S Q : InterfaceProg Sym) (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R))
        (V : Set (𝟙_ (InterfaceProg Sym) ⟶ S)) (W : Set (𝟙_ (InterfaceProg Sym) ⟶ Q)),
      q.tensor (q.tensor U V) W = q.closure (pointSums (pointSums U V) W) ∧
        q.tensor U (q.tensor V W) = q.closure (pointSums U (pointSums V W)) ∧
        (· ≫ (α_ R S Q).hom) '' q.tensor (q.tensor U V) W = q.tensor U (q.tensor V W)) ∧
    (∀ (R S : InterfaceProg Sym) (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R))
        (V : Set (𝟙_ (InterfaceProg Sym) ⟶ S)),
      (· ≫ (β_ R S).hom) '' q.tensor U V = q.tensor V U) ∧
    q.testPolar q.accepted = q.closure {𝟙 (𝟙_ (InterfaceProg Sym))} ∧
    q.IsClosed (q.testPolar q.accepted) ∧
    (∀ (R : InterfaceProg Sym) (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R)), q.IsClosed U →
      (· ≫ eqToHom (tensorObj_tensorUnit R)) '' q.tensor U (q.testPolar q.accepted) = U ∧
        (· ≫ (ρ_ R).hom) '' q.tensor U (q.testPolar q.accepted) = U) ∧
    (∀ (R S : InterfaceProg Sym) (ι : Sort w) (U : ι → Set (𝟙_ (InterfaceProg Sym) ⟶ R))
        (V : Set (𝟙_ (InterfaceProg Sym) ⟶ S)),
      q.tensor (q.closure (⋃ i, U i)) V = q.closure (⋃ i, q.tensor (U i) V)) ∧
    (∀ (R S : InterfaceProg Sym) (ι : Sort w) (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R))
        (V : ι → Set (𝟙_ (InterfaceProg Sym) ⟶ S)),
      q.tensor U (q.closure (⋃ i, V i)) = q.closure (⋃ i, q.tensor U (V i))) ∧
    (∀ (R S : InterfaceProg Sym) (ι : Sort w) (U : ι → Set (𝟙_ (InterfaceProg Sym) ⟶ R)),
      (∀ i, q.IsClosed (U i)) → ∀ V : Set (𝟙_ (InterfaceProg Sym) ⟶ S),
        q.par (⋂ i, U i) V = ⋂ i, q.par (U i) V) ∧
    (∀ (R S : InterfaceProg Sym) (ι : Sort w) (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R))
        (V : ι → Set (𝟙_ (InterfaceProg Sym) ⟶ S)), (∀ i, q.IsClosed (V i)) →
      q.par U (⋂ i, V i) = ⋂ i, q.par U (V i)) ∧
    (∀ (R S : InterfaceProg Sym) (U U' : Set (𝟙_ (InterfaceProg Sym) ⟶ R))
        (V V' : Set (𝟙_ (InterfaceProg Sym) ⟶ S)), U ⊆ U' → V ⊆ V' →
      q.tensor U V ⊆ q.tensor U' V' ∧ q.par U V ⊆ q.par U' V') ∧
    ∀ (R S : InterfaceProg Sym) (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R))
        (V : Set (𝟙_ (InterfaceProg Sym) ⟶ S)),
      q.polar (q.tensor U V) = q.testPar (q.polar U) (q.polar V) ∧
        q.polar (q.par U V) = q.testTensor (q.polar U) (q.polar V) :=
  ⟨fun _ _ E F => ⟨q.polar_pointSums_closure_left E F, q.polar_pointSums_closure_right E F⟩,
    fun _ _ _ hRS hRQ hSQ U V W => by
      rw [← associator_hom_eq_eqToHom hRS hRQ hSQ]
      exact q.image_tensor_associator U V W,
    fun _ _ h U V => by
      rw [← braiding_hom_eq_eqToHom h]
      exact q.image_tensor_braiding U V,
    fun _ _ _ U V W => ⟨q.closure_pointSums_closure_left (pointSums U V) W,
      q.closure_pointSums_closure_right U (pointSums V W), q.image_tensor_associator U V W⟩,
    fun _ _ U V => q.image_tensor_braiding U V,
    by rw [Focus.closure_eq_testPolar, Focus.polar_singleton_id],
    q.isClosed_testPolar _,
    fun R _ hU => ⟨by rw [← rightUnitor_hom_eq_eqToHom R]; exact q.image_tensor_rightUnitor hU,
      q.image_tensor_rightUnitor hU⟩,
    fun _ _ _ U V => q.tensor_closure_iUnion_left U V,
    fun _ _ _ U V => q.tensor_closure_iUnion_right U V,
    fun _ _ _ _ hU V => q.par_iInter_left hU V,
    fun _ _ _ U _ hV => q.par_iInter_right U hV,
    fun _ _ _ _ _ _ hU hV => ⟨q.tensor_mono hU hV, q.par_mono hU hV⟩,
    fun _ _ U V => ⟨by
      rw [Focus.tensor, Focus.polar_closure, Focus.testPar, ← Focus.closure_eq_testPolar,
        ← Focus.closure_eq_testPolar, q.polar_pointSums_closure_left,
        q.polar_pointSums_closure_right], q.polar_par U V⟩⟩

/-! ## Section 3: scalars -/

/-- **Proposition 3.14(5) for the paper's own `Prog`** (Paper III at main 34894def, LOG-022), at
every focus on its scalars: these are equivalent: `q` rejects `s_∞`; `s_∞` is fatal; some scalar
is fatal; (U0); no point of `I` passes every test of `I`. -/
theorem fatalScalars :
    List.TFAE [¬ q scalarInfinity, scalarInfinity ∈ q.fatal, ∃ w, w ∈ q.fatal, q.SatisfiesU0,
      q.testPolar (univ : Set (𝟙_ (InterfaceProg Sym) ⟶ 𝟙_ (InterfaceProg Sym))) = ∅] :=
  q.tfae_of_absorbing scalarInfinity_comp comp_scalarInfinity

/-- **Proposition 3.15 for the paper's own `Prog`** (Paper III at main 34894def, LOG-023), at
every focus `q` on its scalars, the points and the tests of `I`, with `Stab(q)` the absorbed
scalars: (1) `pol{ζ} = q`, `pol(q) = Stab(q)` and `pol(Stab(q)) = q`, each on the points and on
the tests of `I`, so `q` and `Stab(q)` are closed on both, and `cl{ζ} = Stab(q)` on both; (2) for
`K` and `K'` among `Stab(q)` and `q`, the scalars `c` with `c + K ≤ K'` are the absorbed scalars
when `K = K'`, the accepted scalars when `K = Stab(q)` and `K' = q`, and those that satisfy
`pol(q + q)` when `K = q` and `K' = Stab(q)`; (3) `ζ` satisfies `pol(q + q)` exactly when `q` is
closed under sums, and `Stab(q) = q` exactly when `q` accepts `ζ` and is closed under sums; (4) if
`q` is closed under sums, it absorbs every scalar that it accepts, and if `q` absorbs no scalar
other than `ζ` and accepts one other than `ζ`, no scalar satisfies `pol(q + q)`. The scalars of
`Prog` commute and are zero-sum-free (`comp_comm`, `comp_eq_id_iff`). -/
theorem absorbedScalars :
    (q.polar {𝟙 (𝟙_ (InterfaceProg Sym))} = q.accepted ∧
      q.testPolar {𝟙 (𝟙_ (InterfaceProg Sym))} = q.accepted ∧
      q.testPolar q.accepted = q.absorbed ∧ q.polar q.accepted = q.absorbed ∧
      q.testPolar q.absorbed = q.accepted ∧ q.polar q.absorbed = q.accepted ∧
      q.IsClosed q.accepted ∧ q.IsTestClosed q.accepted ∧
      q.IsClosed q.absorbed ∧ q.IsTestClosed q.absorbed ∧
      q.closure {𝟙 (𝟙_ (InterfaceProg Sym))} = q.absorbed ∧
      q.testClosure {𝟙 (𝟙_ (InterfaceProg Sym))} = q.absorbed) ∧
    (∀ c : 𝟙_ (InterfaceProg Sym) ⟶ 𝟙_ (InterfaceProg Sym),
      (MapsTo (· ≫ c) q.absorbed q.absorbed ↔ c ∈ q.absorbed) ∧
      (MapsTo (· ≫ c) q.accepted q.accepted ↔ c ∈ q.absorbed) ∧
      (MapsTo (· ≫ c) q.absorbed q.accepted ↔ q c) ∧
      (MapsTo (· ≫ c) q.accepted q.absorbed ↔ c ∈ q.polar q.sums)) ∧
    (𝟙 (𝟙_ (InterfaceProg Sym)) ∈ q.polar q.sums ↔ q.ClosedUnderSums) ∧
    (q.absorbed = q.accepted ↔ q (𝟙 (𝟙_ (InterfaceProg Sym))) ∧ q.ClosedUnderSums) ∧
    (q.ClosedUnderSums → ∀ c, q c → c ∈ q.absorbed) ∧
    (q.absorbed = {𝟙 (𝟙_ (InterfaceProg Sym))} →
      ∀ a, q a → a ≠ 𝟙 (𝟙_ (InterfaceProg Sym)) → q.polar q.sums = ∅) :=
  ⟨⟨q.polar_singleton_id, Set.ext fun _ => by simp [Focus.mem_testPolar],
      q.testPolar_accepted_of_comm comp_comm, q.polar_accepted,
      q.testPolar_absorbed, q.polar_absorbed_of_comm comp_comm, q.isClosed_accepted,
      q.isTestClosed_accepted comp_comm, q.isClosed_absorbed comp_comm, q.isTestClosed_absorbed,
      q.closure_singleton_id comp_comm, q.testClosure_singleton_id⟩,
    fun _ => ⟨q.mapsTo_absorbed_absorbed_iff, q.mapsTo_accepted_accepted_iff,
      q.mapsTo_absorbed_accepted_iff comp_comm, q.mapsTo_accepted_absorbed_iff⟩,
    q.id_mem_polar_sums_iff, q.absorbed_eq_accepted_iff,
    fun hs _ hc => q.absorbed_of_closed_under_sums hs hc,
    fun habs _ ha ha1 =>
      q.polar_sums_eq_empty (fun a b h => ((comp_eq_id_iff a b).1 h).1) habs ha ha1⟩

/-! ## Theorem 4.2: adjoints -/

/-- **Theorem 4.2(1) for the paper's own `Prog`** (Paper III at main 34894def, LOG-029):
`L(R) = (R, false, true)` is an interval type exactly when `q` rejects `s_∞`. -/
theorem isInterval_allTests_iff (R : InterfaceProg Sym) :
    IsInterval q (allTests q R) ↔ ¬ q scalarInfinity :=
  allTests_isInterval_iff_of_absorbing scalarInfinity_comp comp_scalarInfinity (zeroPoint R)
    (zeroTest R)

/-- **Theorem 4.2(1)** for the paper's own `Prog`: `G(R) = (R, true, false)` is an interval type
exactly when `q` rejects `s_∞`. -/
theorem isInterval_allPoints_iff (R : InterfaceProg Sym) :
    IsInterval q (allPoints q R) ↔ ¬ q scalarInfinity :=
  allPoints_isInterval_iff_of_absorbing scalarInfinity_comp comp_scalarInfinity (zeroPoint R)
    (zeroTest R)

/-- The direction of Proposition 3.19(1) (Paper III at main 34894def, LOG-027) that Theorem 4.2
uses, for the paper's own `Prog`: if `q` rejects `s_∞`, `false` is closed on the points and on the
tests of every interface. -/
theorem isClosed_empty_of_not (hqz : ¬ q scalarInfinity) (R : InterfaceProg Sym) :
    q.IsClosed (∅ : Set (𝟙_ (InterfaceProg Sym) ⟶ R)) ∧
      q.IsTestClosed (∅ : Set (R ⟶ 𝟙_ (InterfaceProg Sym))) :=
  ⟨allTests_isInterval_iff.1 ((isInterval_allTests_iff q R).2 hqz),
    allPoints_isInterval_iff.1 ((isInterval_allPoints_iff q R).2 hqz)⟩

/-- **Theorem 4.2(4)** for the paper's own `Prog`: `L'(R) = L(R)` exactly when `q` rejects
`s_∞`. -/
theorem closedAllTests_eq_allTests_iff (R : InterfaceProg Sym) :
    closedAllTests q R = allTests q R ↔ ¬ q scalarInfinity := by
  rw [SlackType.closedAllTests_eq_allTests_iff, ← allTests_isInterval_iff,
    isInterval_allTests_iff]

/-- **Theorem 4.2(4)** for the paper's own `Prog`: `G'(R) = G(R)` exactly when `q` rejects
`s_∞`. -/
theorem closedAllPoints_eq_allPoints_iff (R : InterfaceProg Sym) :
    closedAllPoints q R = allPoints q R ↔ ¬ q scalarInfinity := by
  rw [SlackType.closedAllPoints_eq_allPoints_iff, ← allPoints_isInterval_iff,
    isInterval_allPoints_iff]

/-- **Theorem 4.2(3)** for the paper's own `Prog`: if `q` rejects `s_∞`, then `L ⊣ U` on interval
types, with identities as units and counits. -/
noncomputable def intervalAllTestsAdjunction (hqz : ¬ q scalarInfinity) :
    (IsInterval q).lift (allTestsFunctor q)
        (fun R => allTests_isInterval_iff.2 (isClosed_empty_of_not q hqz R).1) ⊣
      (IsInterval q).ι ⋙ SlackType.forget q :=
  IntervalType.allTestsAdjunction q fun R => (isClosed_empty_of_not q hqz R).1

/-- **Theorem 4.2(3)** for the paper's own `Prog`: if `q` rejects `s_∞`, then `U ⊣ G` on interval
types, with identities as units and counits. -/
noncomputable def intervalAllPointsAdjunction (hqz : ¬ q scalarInfinity) :
    (IsInterval q).ι ⋙ SlackType.forget q ⊣
      (IsInterval q).lift (allPointsFunctor q)
        (fun R => allPoints_isInterval_iff.2 (isClosed_empty_of_not q hqz R).2) :=
  IntervalType.allPointsAdjunction q fun R => (isClosed_empty_of_not q hqz R).2

/-- **Theorem 4.2(3)** for the paper's own `Prog`: if `q` rejects `s_∞`, then `L ⊣ U` on tight
types, with identities as units and counits. -/
noncomputable def tightAllTestsAdjunction (hqz : ¬ q scalarInfinity) :
    (IsTight q).lift (allTestsFunctor q)
        (fun R => isTight_allTests (isClosed_empty_of_not q hqz R).1) ⊣
      (IsTight q).ι ⋙ SlackType.forget q :=
  TightType.allTestsAdjunction q fun R => (isClosed_empty_of_not q hqz R).1

/-- **Theorem 4.2(3)** for the paper's own `Prog`: if `q` rejects `s_∞`, then `U ⊣ G` on tight
types, with identities as units and counits. -/
noncomputable def tightAllPointsAdjunction (hqz : ¬ q scalarInfinity) :
    (IsTight q).ι ⋙ SlackType.forget q ⊣
      (IsTight q).lift (allPointsFunctor q)
        (fun R => isTight_allPoints (isClosed_empty_of_not q hqz R).2) :=
  TightType.allPointsAdjunction q fun R => (isClosed_empty_of_not q hqz R).2

/-- **Theorem 4.2 for the paper's own `Prog`** (Paper III at main 34894def, LOG-029), at every
focus on its scalars: (1) `L(R)` and `G(R)` are interval types exactly when `q` rejects `s_∞`,
that is, when `q` satisfies (U0), and then they are tight; (2) every morphism `R → S` is a map
`L(R) → B`, and every morphism `S → R` a map `B → G(R)`, for every type `B` on `S`; (3)
`L ⊣ U ⊣ G` with identities as units and counits on slack types
(`SlackType.allTestsAdjunction`, `SlackType.allPointsAdjunction`), and, if `q` rejects `s_∞`, on
interval and on tight types (`intervalAllTestsAdjunction`, `intervalAllPointsAdjunction`,
`tightAllTestsAdjunction`, `tightAllPointsAdjunction`), and on slack, interval and tight types
`U` is faithful and preserves every limit and every colimit that exists; (4) `L'(R)` and `G'(R)`
are tight, every morphism `R → S` is a map `L'(R) → B`, and every morphism `S → R` a map
`B → G'(R)`, for every interval type `B` on `S`, so `L' ⊣ U ⊣ G'` with identities as units and
counits on interval and on tight types (`IntervalType.closedAllTestsAdjunction`,
`IntervalType.closedAllPointsAdjunction`, `TightType.closedAllTestsAdjunction`,
`TightType.closedAllPointsAdjunction`), and `L' = L` and `G' = G` exactly when `q` rejects
`s_∞`. -/
theorem adjoints :
    (∀ R : InterfaceProg Sym,
      (IsInterval q (allTests q R) ↔ ¬ q scalarInfinity) ∧
      (IsInterval q (allPoints q R) ↔ ¬ q scalarInfinity) ∧
      (¬ q scalarInfinity → IsTight q (allTests q R) ∧ IsTight q (allPoints q R))) ∧
    (¬ q scalarInfinity ↔ q.SatisfiesU0) ∧
    (∀ (R : InterfaceProg Sym) (B : SlackType q),
      (∀ f : R ⟶ B.interface, IsMap (allTests q R) B f) ∧
        ∀ f : B.interface ⟶ R, IsMap B (allPoints q R) f) ∧
    (∀ R : InterfaceProg Sym, (SlackType.allTestsAdjunction q).unit.app R = 𝟙 R ∧
      (SlackType.allPointsAdjunction q).counit.app R = 𝟙 R) ∧
    (∀ B : SlackType q, ((SlackType.allTestsAdjunction q).counit.app B).hom = 𝟙 B.interface ∧
      ((SlackType.allPointsAdjunction q).unit.app B).hom = 𝟙 B.interface) ∧
    (∀ (hqz : ¬ q scalarInfinity) (R : InterfaceProg Sym),
      (intervalAllTestsAdjunction q hqz).unit.app R = 𝟙 R ∧
      (intervalAllPointsAdjunction q hqz).counit.app R = 𝟙 R ∧
      (tightAllTestsAdjunction q hqz).unit.app R = 𝟙 R ∧
      (tightAllPointsAdjunction q hqz).counit.app R = 𝟙 R) ∧
    (∀ (hqz : ¬ q scalarInfinity) (B : IntervalType q),
      ((intervalAllTestsAdjunction q hqz).counit.app B).hom.hom = 𝟙 B.obj.interface ∧
      ((intervalAllPointsAdjunction q hqz).unit.app B).hom.hom = 𝟙 B.obj.interface) ∧
    (∀ (hqz : ¬ q scalarInfinity) (B : TightType q),
      ((tightAllTestsAdjunction q hqz).counit.app B).hom.hom = 𝟙 B.obj.interface ∧
      ((tightAllPointsAdjunction q hqz).unit.app B).hom.hom = 𝟙 B.obj.interface) ∧
    (SlackType.forget q).Faithful ∧ (IntervalType.forget q).Faithful ∧
    (TightType.forget q).Faithful ∧
    Limits.PreservesLimitsOfSize.{w, w'} (SlackType.forget q) ∧
    Limits.PreservesColimitsOfSize.{w, w'} (SlackType.forget q) ∧
    Limits.PreservesLimitsOfSize.{w, w'} (IntervalType.forget q) ∧
    Limits.PreservesColimitsOfSize.{w, w'} (IntervalType.forget q) ∧
    Limits.PreservesLimitsOfSize.{w, w'} (TightType.forget q) ∧
    Limits.PreservesColimitsOfSize.{w, w'} (TightType.forget q) ∧
    (∀ R : InterfaceProg Sym, IsTight q (closedAllTests q R) ∧ IsTight q (closedAllPoints q R)) ∧
    (∀ (R : InterfaceProg Sym) (B : SlackType q), IsInterval q B →
      (∀ f : R ⟶ B.interface, IsMap (closedAllTests q R) B f) ∧
        ∀ f : B.interface ⟶ R, IsMap B (closedAllPoints q R) f) ∧
    (∀ R : InterfaceProg Sym, (IntervalType.closedAllTestsAdjunction q).unit.app R = 𝟙 R ∧
      (IntervalType.closedAllPointsAdjunction q).counit.app R = 𝟙 R ∧
      (TightType.closedAllTestsAdjunction q).unit.app R = 𝟙 R ∧
      (TightType.closedAllPointsAdjunction q).counit.app R = 𝟙 R) ∧
    (∀ B : IntervalType q,
      ((IntervalType.closedAllTestsAdjunction q).counit.app B).hom.hom = 𝟙 B.obj.interface ∧
      ((IntervalType.closedAllPointsAdjunction q).unit.app B).hom.hom = 𝟙 B.obj.interface) ∧
    (∀ B : TightType q,
      ((TightType.closedAllTestsAdjunction q).counit.app B).hom.hom = 𝟙 B.obj.interface ∧
      ((TightType.closedAllPointsAdjunction q).unit.app B).hom.hom = 𝟙 B.obj.interface) ∧
    ∀ R : InterfaceProg Sym, (closedAllTests q R = allTests q R ↔ ¬ q scalarInfinity) ∧
      (closedAllPoints q R = allPoints q R ↔ ¬ q scalarInfinity) :=
  ⟨fun R => ⟨isInterval_allTests_iff q R, isInterval_allPoints_iff q R, fun hqz =>
      ⟨isTight_allTests (isClosed_empty_of_not q hqz R).1,
        isTight_allPoints (isClosed_empty_of_not q hqz R).2⟩⟩,
    (fatalScalars q).out 1 4,
    fun _ B => ⟨isMap_allTests B, isMap_allPoints B⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
    inferInstance, inferInstance, inferInstance,
    SlackType.forget_preservesLimits, SlackType.forget_preservesColimits,
    IntervalType.forget_preservesLimits q, IntervalType.forget_preservesColimits q,
    TightType.forget_preservesLimits q, TightType.forget_preservesColimits q,
    fun R => ⟨isTight_closedAllTests R, isTight_closedAllPoints R⟩,
    fun _ _ hB => ⟨isMap_closedAllTests hB, isMap_closedAllPoints hB⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun R => ⟨closedAllTests_eq_allTests_iff q R, closedAllPoints_eq_allPoints_iff q R⟩⟩

end Contraction.AtOne.InterfaceProg
