import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ProgPars
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.DisjointInterfaces
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceCurrying

/-!
# The slack tensor and the interval formulas in the paper's own `Prog`

Paper III (Logic) at main 2edd31c7, Definition 4.9 (LOG-036), Proposition 4.10 (LOG-037) and
Theorem 4.11 (LOG-038), for the paper's own `Prog` (`InterfaceProg Sym`), at every focus on its
scalars, with the dual on `R*` of `Lists/AtOne/Logic/ProgDuals.lean`:

* an isomorphism of slack types whose morphism is an identity `eqToHom` along an equality of
  interfaces is an equality (`Logic.SlackType.eq_of_iso_hom_eqToHom`, over any category); so, in
  the paper's own `Prog`, `A ⅋s B = (A* ⊗s B*)*` and `⊥s = 1s*`
  (`InterfaceProg.par_eq_dualType_tensor`, `InterfaceProg.slackParUnit_eq_dualType_tensorUnit`),
  `A ⅋ B = (A* ⊗ B*)*` and `⊥ = 1*` (`InterfaceProg.intervalPar_eq_dualType_intervalTensor`,
  `InterfaceProg.parUnit_eq_dualType_intervalUnit`), Proposition 4.10(3), `A ⊗s 1s = A`
  (`InterfaceProg.tensor_tensorUnit`), the last sentence of Proposition 4.10(4), `A* ⅋s ⊥s = A*`
  (`InterfaceProg.linearHom_slackParUnit`), and for interval types `A* ⅋ ⊥ = A*`, Theorem 4.11(3)
  (`InterfaceProg.intervalHom_parUnit`), all equalities;
* Proposition 4.10(1) on the series: placed in the symbols of `R` and `S`, a point of
  `R ⊸ S = R* ⊗ S` has the series of the morphism `R ⟶ S` that it names
  (`InterfaceProg.relabel_homPoint`, `InterfaceProg.relabel_pointHom`), and the test `u + y` has
  the series `u + y` (`InterfaceProg.relabel_evalTest`);
* Theorem 4.11(2): for closed `K` and `W`, the points of `pol(K) ⅋ W` are the morphisms `f` with
  `f ∘ K ≤ W`, the maps `⟨K, K⟩ ⟶ ⟨W, W⟩` (`InterfaceProg.mem_par_polar_iff`,
  `InterfaceProg.mem_par_polar_iff_isMap`), and `C(A, B) = (pol(U) ⅋ V) ∧ (pol(U') ⅋ V')`
  (`InterfaceProg.setOf_isMap_eq_par`);
* the parts of Theorem 4.11 proved here for the paper's own `Prog`, in one statement
  (`InterfaceProg.intervalFormulas`).

Package declarations used: `Logic.Prog.Hom.series` (from `ExecutionRules/Category.lean`);
`Logic.ExecutionRules`, `Logic.ExecutionRules.relabel`, `Logic.ExecutionRules.relabel_congr`,
`Logic.ExecutionRules.relabel_refl` (from `ExecutionRules/Rules.lean`); `InterfaceProg.dualType`,
`InterfaceProg.intervalHomDualIso`, `InterfaceProg.linearHomDualIso`,
`InterfaceProg.polar_image_testPoint` (from `Lists/AtOne/Logic/ProgDuals.lean`);
`InterfaceProg.dualType_closePointsObj`, `InterfaceProg.dual_tensorUnit`,
`InterfaceProg.dual_tensor_dual`, `InterfaceProg.inlAt`, `InterfaceProg.inlAt_ne_inrAt`,
`InterfaceProg.inrAt`, `InterfaceProg.parDualIso`, `InterfaceProg.parUnitDualIso`,
`InterfaceProg.slackParUnitDualIso`, `InterfaceProg.sumOfTests_pointTest` (from
`Lists/AtOne/Logic/ProgPars.lean`); `InterfaceProg.rightUnitor_hom_eq_eqToHom`,
`InterfaceProg.tensorObj_tensorUnit` (from `Lists/AtOne/Prog/DisjointInterfaces.lean`);
`InterfaceProg.curry_rightUnitor_hom_comp`, `InterfaceProg.relabel_cup_whiskerLeft` (from
`Lists/AtOne/Prog/InterfaceCurrying.lean`); `InterfaceProg.pointTest`, `InterfaceProg.testPoint`
(from `Lists/AtOne/Prog/InterfaceDuals.lean`); `InterfaceProg.pointAt`,
`InterfaceProg.relabel_sumOfTests`, `InterfaceProg.relabel_testAt_pointTest`,
`InterfaceProg.tensorAt`, `InterfaceProg.testAt` (from
`Lists/AtOne/Prog/InterfaceEvaluations.lean`); `Interface.symbols`, `InterfaceProg`,
`InterfaceProg.dual` (from `Lists/AtOne/Prog/Interfaces.lean`); `Logic.SlackType.intervalHom`,
`Logic.SlackType.linearHom`, `Logic.evalTest`, `Logic.homPoint`, `Logic.homPoint_pointHom`,
`Logic.pointHom`, `Logic.point_comp_evalTest` (from `Types/Currying.lean`);
`Logic.SlackType.isMap_iff_testPolar`, `Logic.SlackType.isMap_ival_iff`, `Logic.SlackType.ival`
(from `Types/Intervals.lean`); `Logic.SlackType.slackParUnit` (from `Types/Monoidal.lean`);
`Logic.SlackType.intervalPar`, `Logic.SlackType.par` (from `Types/Par.lean`); `Logic.Focus`,
`Logic.Focus.IsClosed`, `Logic.Focus.closure_eq_testPolar`, `Logic.Focus.isClosed_testPolar`,
`Logic.Focus.polar`, `Logic.Focus.testPolar` (from `Types/Polars.lean`); `Logic.Focus.par`,
`Logic.SlackType.intervalTensor`, `Logic.SlackType.intervalUnit`, `Logic.SlackType.parUnit`,
`Logic.SlackType.tensor`, `Logic.SlackType.tensorUnit`, `Logic.SlackType.tensorUnitIso`,
`Logic.sumOfTests`, `Logic.testSums` (from `Types/Tensor.lean`); `Logic.SlackType`,
`Logic.SlackType.Hom`, `Logic.SlackType.Hom.hom`, `Logic.SlackType.Hom.map_points`,
`Logic.SlackType.Hom.map_tests`, `Logic.SlackType.IsInterval`, `Logic.SlackType.IsMap`,
`Logic.SlackType.interface`, `Logic.SlackType.points`, `Logic.SlackType.tests` (from
`Types/Types.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.Logic

open CategoryTheory

namespace SlackType

variable {C : Type*} [Category C] {I K : C} {q : Focus I K}

/-- **Slack types related by an isomorphism along an identity are equal**: when the morphism of
an isomorphism `A ≅ B` is the identity `eqToHom e` along an equality `e` of the interfaces, then
`A = B`, as the isomorphism and its inverse send the points and the tests of each type into
those of the other. In the paper's own `Prog` this applies to the isomorphisms whose morphism is
`eqToHom` along an equality of interfaces, the identity on series: the right unitor
`R ⊗ I = R` and the identity `(R* ⊗ S*)* = R ⊗ S` are such. -/
theorem eq_of_iso_hom_eqToHom {A B : SlackType q} (i : A ≅ B) (e : A.interface = B.interface)
    (h : i.hom.hom = eqToHom e) : A = B := by
  obtain ⟨R, U, X, hUX⟩ := A
  obtain ⟨S, V, Y, hVY⟩ := B
  change R = S at e
  subst e
  rw [eqToHom_refl] at h
  have hinv : i.inv.hom = 𝟙 R := by
    have h1 : i.hom.hom ≫ i.inv.hom = 𝟙 R := congrArg Hom.hom i.hom_inv_id
    rwa [h, Category.id_comp] at h1
  have hU : U = V := by
    refine Set.Subset.antisymm (fun u hu => ?_) (fun v hv => ?_)
    · simpa [h] using i.hom.map_points hu
    · simpa [hinv] using i.inv.map_points hv
  have hX : X = Y := by
    refine Set.Subset.antisymm (fun x hx => ?_) (fun y hy => ?_)
    · simpa [hinv] using i.inv.map_tests hx
    · simpa [h] using i.hom.map_tests hy
  subst hU hX
  rfl

end SlackType

end Contraction.Logic

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory MonoidalClosed Function Set Contraction.Logic
  Contraction.Logic.SlackType

universe u

namespace InterfaceProg

open ExecutionRules

variable {Sym : Type u} [Infinite Sym]

/-! ## The point that names a morphism has its series -/

/-- The symbols of `R* ⊗ S`, placed in those of `R` and `S`. -/
noncomputable abbrev dualLeftAt (R S : InterfaceProg Sym) :
    (R.dual ⊗ S).symbols ↪ R.symbols ⊕ S.symbols :=
  tensorAt (R := R.dual) (S := S) (inlAt R S) (inrAt R S) (inlAt_ne_inrAt R S)

/-- **The point that names a morphism has its series** (Paper III at main 2edd31c7, Proposition
4.10(1), LOG-037): placed in the symbols of `R` and `S`, the point `homPoint f` of
`R ⊸ S = R* ⊗ S` that names a morphism `f : R ⟶ S` has the series of `f`. -/
theorem relabel_homPoint {R S : InterfaceProg Sym} (f : R ⟶ S) :
    relabel (pointAt (dualLeftAt R S)) (homPoint f).hom.series = f.hom.series :=
  ((congrArg (fun g : 𝟙_ (InterfaceProg Sym) ⟶ R.dual ⊗ S =>
      relabel (pointAt (dualLeftAt R S)) g.hom.series) (curry_rightUnitor_hom_comp f)).trans
    (relabel_cup_whiskerLeft (inlAt R S) (inrAt R S) (inlAt_ne_inrAt R S) f)).trans
    ((relabel_congr (e' := Embedding.refl _) (by rintro (a | b) <;> rfl) _).trans
      (relabel_refl _))

/-- **A point of `R ⊸ S` has the series of the morphism that it names** (Proposition 4.10(1)):
placed in the symbols of `R` and `S`, a point `g` of `R ⊸ S = R* ⊗ S` has the series of
`pointHom g : R ⟶ S`. -/
theorem relabel_pointHom {R S : InterfaceProg Sym}
    (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj S) :
    relabel (pointAt (dualLeftAt R S)) g.hom.series = (pointHom g).hom.series := by
  have h := relabel_homPoint (pointHom g)
  rwa [homPoint_pointHom] at h

/-- **The test `u + y` of `R ⊸ S` has the series `u + y`** (Proposition 4.10(1)): placed in the
symbols of `R` and `S`, the test `evalTest u y` of `R ⊸ S = R* ⊗ S`, for a point `u` of `R` and a
test `y` of `S`, has the sum of the series of `u` and `y`. -/
theorem relabel_evalTest {R S : InterfaceProg Sym} (u : 𝟙_ (InterfaceProg Sym) ⟶ R)
    (y : S ⟶ 𝟙_ (InterfaceProg Sym)) :
    relabel (testAt (dualLeftAt R S)) (evalTest (S := S) u y).hom.series =
      relabel (pointAt (inlAt R S)) u.hom.series + relabel (testAt (inrAt R S)) y.hom.series :=
  calc relabel (testAt (dualLeftAt R S)) (evalTest (S := S) u y).hom.series
      = relabel (testAt (dualLeftAt R S)) (sumOfTests (pointTest R u) y).hom.series :=
        congrArg (fun z : R.dual ⊗ S ⟶ 𝟙_ (InterfaceProg Sym) =>
          relabel (testAt (dualLeftAt R S)) z.hom.series) (sumOfTests_pointTest u y).symm
    _ = relabel (testAt (inlAt R S)) (pointTest R u).hom.series +
          relabel (testAt (inrAt R S)) y.hom.series :=
        relabel_sumOfTests (R := R.dual) (inlAt R S) (inrAt R S) (inlAt_ne_inrAt R S)
          (pointTest R u) y
    _ = _ := congrArg (· + relabel (testAt (inrAt R S)) y.hom.series)
          (relabel_testAt_pointTest (inlAt R S) u)

/-! ## Isomorphisms along identities are equalities -/

variable (q : Focus (𝟙_ (InterfaceProg Sym)) (𝟙_ (InterfaceProg Sym)))

/-- **`A ⅋s B = (A* ⊗s B*)*`** (Paper III at main 2edd31c7, Definition 4.9, LOG-036, as
Proposition 4.10, LOG-037, uses it), an equality of slack types: the par, which Lean defines
without duals, is the dual of the slack tensor of the duals. -/
theorem par_eq_dualType_tensor (A B : SlackType q) :
    SlackType.par A B = dualType q (SlackType.tensor (dualType q A) (dualType q B)) :=
  eq_of_iso_hom_eqToHom (parDualIso q A B) (dual_tensor_dual A.interface B.interface).symm rfl

/-- **`⊥s = 1s*`** (Definition 4.9, LOG-036), an equality of slack types: the unit of the slack
par is the dual of the unit of the slack tensor. -/
theorem slackParUnit_eq_dualType_tensorUnit :
    slackParUnit q = dualType q (SlackType.tensorUnit q) :=
  eq_of_iso_hom_eqToHom (slackParUnitDualIso q) dual_tensorUnit.symm rfl

/-- **`A ⅋ B = (A* ⊗ B*)*` for interval types** (Definition 4.9, LOG-036, as Theorem 4.11,
LOG-038, uses it), an equality: the interval par `clt(A ⅋s B)` is the dual of the interval tensor
of the duals. -/
theorem intervalPar_eq_dualType_intervalTensor (A B : SlackType q) :
    intervalPar A B = dualType q (intervalTensor (dualType q A) (dualType q B)) := by
  rw [intervalPar, par_eq_dualType_tensor, intervalTensor, dualType_closePointsObj]

/-- **`⊥ = 1*`** (Definition 4.9, LOG-036), an equality: the unit `(I, q, pol(q))` of the
interval par is the dual of the unit `(I, pol(q), q)` of the interval tensor. -/
theorem parUnit_eq_dualType_intervalUnit : parUnit q = dualType q (intervalUnit q) :=
  eq_of_iso_hom_eqToHom (parUnitDualIso q) dual_tensorUnit.symm rfl

/-- **`A ⊗s 1s = A`** (Paper III at main 2edd31c7, Proposition 4.10(3), LOG-037), an equality of
slack types: the right unitor of the paper's own `Prog` is the identity of `R ⊗ I = R`. -/
theorem tensor_tensorUnit (A : SlackType q) : SlackType.tensor A (SlackType.tensorUnit q) = A :=
  eq_of_iso_hom_eqToHom (SlackType.tensorUnitIso A) (tensorObj_tensorUnit A.interface)
    (rightUnitor_hom_eq_eqToHom A.interface)

/-- **The internal hom from `A` to `⊥s` is `A*`** (Proposition 4.10(4), last sentence), an
equality of slack types: `A* ⅋s ⊥s = A*`, as the right unitor of the paper's own `Prog` is the
identity of `R* ⊗ I = R*`. -/
theorem linearHom_slackParUnit (A : SlackType q) : linearHom A (slackParUnit q) = dualType q A :=
  eq_of_iso_hom_eqToHom (linearHomDualIso A) (tensorObj_tensorUnit A.interface.dual)
    (rightUnitor_hom_eq_eqToHom A.interface.dual)

/-- **The internal hom from an interval type `A` to `⊥` is `A*`** (Paper III at main 2edd31c7,
Theorem 4.11(3), LOG-038), an equality: `A* ⅋ ⊥ = A*`, as the right unitor of the paper's own
`Prog` is the identity of `R* ⊗ I = R*`. -/
theorem intervalHom_parUnit (A : SlackType q) (hA : IsInterval q A) :
    intervalHom A (parUnit q) = dualType q A :=
  eq_of_iso_hom_eqToHom (intervalHomDualIso A hA) (tensorObj_tensorUnit A.interface.dual)
    (rightUnitor_hom_eq_eqToHom A.interface.dual)

/-! ## Theorem 4.11(2): the points of `pol(K) ⅋ W` are morphisms -/

/-- **The points of `pol(K) ⅋ W` are the morphisms `f` with `f ∘ K ≤ W`** (Paper III at main
2edd31c7, Theorem 4.11(2), LOG-038): for closed predicates `K` and `W` on the points of `R` and
`S`, a point `g` of `R* ⊗ S` satisfies the par of `pol(K)`, read on the points of `R*`, and `W`
exactly when the morphism that it names sends `K` into `W`; `g` has the series of that morphism
(`relabel_pointHom`). -/
theorem mem_par_polar_iff {R S : InterfaceProg Sym} {K : Set (𝟙_ (InterfaceProg Sym) ⟶ R)}
    {W : Set (𝟙_ (InterfaceProg Sym) ⟶ S)} (hK : q.IsClosed K) (hW : q.IsClosed W)
    (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj S) :
    g ∈ q.par (testPoint R '' q.polar K) W ↔ MapsTo (· ≫ pointHom g) K W := by
  have hpol : q.polar (testPoint R '' q.polar K) = pointTest R '' K := by
    rw [polar_image_testPoint, ← Focus.closure_eq_testPolar, hK]
  have key : ∀ (u : 𝟙_ (InterfaceProg Sym) ⟶ R) (y : S ⟶ 𝟙_ (InterfaceProg Sym)),
      g ≫ sumOfTests (pointTest R u) y = u ≫ pointHom g ≫ y := fun u y =>
    (congrArg (g ≫ ·) (sumOfTests_pointTest u y)).trans (point_comp_evalTest g u y)
  change g ∈ q.testPolar (testSums (q.polar (testPoint R '' q.polar K)) (q.polar W)) ↔ _
  rw [hpol]
  constructor
  · intro hg u hu
    show u ≫ pointHom g ∈ W
    rw [← hW]
    intro y hy
    have h : q (g ≫ sumOfTests (pointTest R u) y) := hg ⟨pointTest R u, ⟨u, hu, rfl⟩, y, hy, rfl⟩
    rw [key] at h
    change q ((u ≫ pointHom g) ≫ y)
    rwa [Category.assoc]
  · rintro hg _ ⟨_, ⟨u, hu, rfl⟩, y, hy, rfl⟩
    show q (g ≫ sumOfTests (pointTest R u) y)
    rw [key, ← Category.assoc]
    exact hy (hg hu)

/-- **The points of `pol(K) ⅋ W` are the maps `⟨K, K⟩ ⟶ ⟨W, W⟩`** (Theorem 4.11(2)): for closed
`K` and `W`, a point `g` of `R* ⊗ S` satisfies `pol(K) ⅋ W` exactly when the morphism that it
names is a map of tight types `⟨K, K⟩ ⟶ ⟨W, W⟩`. -/
theorem mem_par_polar_iff_isMap {R S : InterfaceProg Sym} {K : Set (𝟙_ (InterfaceProg Sym) ⟶ R)}
    {W : Set (𝟙_ (InterfaceProg Sym) ⟶ S)} (hK : q.IsClosed K) (hW : q.IsClosed W)
    (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj S) :
    g ∈ q.par (testPoint R '' q.polar K) W ↔
      IsMap (ival q K K subset_rfl) (ival q W W subset_rfl) (pointHom g) :=
  (mem_par_polar_iff q hK hW g).trans
    ((isMap_ival_iff subset_rfl subset_rfl hW (pointHom g)).trans (and_self_iff)).symm

/-- **The maps `A ⟶ B` are the points satisfying `(pol(U) ⅋ V) ∧ (pol(U') ⅋ V')`** (Theorem
4.11(2)): `C(A, B) = (pol(U) ⅋ V) ∧ (pol(U') ⅋ V')` for interval types `A = ⟨U, U'⟩` and
`B = ⟨V, V'⟩`, with `pol(U)` and `pol(U')` read on the points of `R*`, as predicates on the
points of `R ⊸ S = R* ⊗ S`. -/
theorem setOf_isMap_eq_par {A B : SlackType q} (hA : IsInterval q A) (hB : IsInterval q B) :
    {g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom A.interface).obj B.interface |
        IsMap A B (pointHom g)} =
      q.par (testPoint A.interface '' q.polar A.points) B.points ∩
        q.par (testPoint A.interface '' q.polar (q.testPolar A.tests)) (q.testPolar B.tests) :=
  Set.ext fun g => (isMap_iff_testPolar hA.2 (pointHom g)).trans
    (and_congr (mem_par_polar_iff q hA.1 hB.1 g).symm
      (mem_par_polar_iff q (q.isClosed_testPolar _) (q.isClosed_testPolar _) g).symm)

/-- **Theorem 4.11** (Paper III at main 2edd31c7, LOG-038) for the paper's own `Prog`, with its
par, its units and its duals: `A ⅋ B = (A* ⊗ B*)*` and `⊥ = 1*` as equalities, by which
`Contraction.Logic.SlackType.intervalPar_eq_ival` and `Contraction.Logic.SlackType.parUnit_eq_ival`
are the formulas of (1); for (2), the points of `pol(K) ⅋ W` are the maps `⟨K, K⟩ ⟶ ⟨W, W⟩`,
each point with the series of the morphism that it names, and `C(A, B)` is
`(pol(U) ⅋ V) ∧ (pol(U') ⅋ V')`; and for (3), the internal hom from `A` to `⊥` is `A*`, an
equality, the rest of (3) being `Contraction.Logic.SlackType.intervalStarAutonomy` at
`isDualising_unit`. -/
theorem intervalFormulas :
    (∀ A B : SlackType q,
      intervalPar A B = dualType q (intervalTensor (dualType q A) (dualType q B))) ∧
    parUnit q = dualType q (intervalUnit q) ∧
    (∀ {R S : InterfaceProg Sym} {K : Set (𝟙_ (InterfaceProg Sym) ⟶ R)}
      {W : Set (𝟙_ (InterfaceProg Sym) ⟶ S)}, q.IsClosed K → q.IsClosed W →
      ∀ g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj S, g ∈ q.par (testPoint R '' q.polar K) W ↔
        IsMap (ival q K K subset_rfl) (ival q W W subset_rfl) (pointHom g)) ∧
    (∀ {R S : InterfaceProg Sym} (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj S),
      relabel (pointAt (dualLeftAt R S)) g.hom.series = (pointHom g).hom.series) ∧
    (∀ {A B : SlackType q}, IsInterval q A → IsInterval q B →
      {g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom A.interface).obj B.interface |
          IsMap A B (pointHom g)} =
        q.par (testPoint A.interface '' q.polar A.points) B.points ∩
          q.par (testPoint A.interface '' q.polar (q.testPolar A.tests))
            (q.testPolar B.tests)) ∧
    (∀ A : SlackType q, IsInterval q A → intervalHom A (parUnit q) = dualType q A) :=
  ⟨intervalPar_eq_dualType_intervalTensor q, parUnit_eq_dualType_intervalUnit q,
    fun hK hW g => mem_par_polar_iff_isMap q hK hW g, relabel_pointHom,
    fun hA hB => setOf_isMap_eq_par q hA hB, intervalHom_parUnit q⟩

end InterfaceProg

end Contraction.AtOne
