import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ProgSlackTensor

/-!
# Currying the slack tensor in the paper's own `Prog`

Paper III (Logic) at main 2edd31c7, Proposition 4.10(2) (LOG-037), for the paper's own `Prog`
(`InterfaceProg Sym`), at every focus on its scalars, with the dual `A* = (R*, X, U)` of
`Lists/AtOne/Logic/ProgDuals.lean` and the par `A* ⅋s B` the internal hom, an equality
(`Lists/AtOne/Logic/ProgPars.lean`), for slack types `A = (R, U, X)`, `B = (S, V, Y)` and
`C = (Q, W, Z)`:

* currying in the paper's factor, on the same series: a morphism `f : R ⊗ S ⟶ Q` is a map
  `A ⊗s B ⟶ C` exactly when a morphism `g : R ⟶ S* ⊗ Q` with the series of `f`, both placed in
  the symbols of `R`, `S` and `Q`, is a map `A ⟶ B* ⅋s C`
  (`InterfaceProg.isMap_tensor_iff_isMap_par`); that `g` is `InterfaceProg.curryRight f`
  (`InterfaceProg.isMap_par_curryRight_iff`);
* the conditions (i) to (iii) as executions: `f` is a map `A ⊗s B ⟶ C` exactly when, for points
  `u` with `U(u)` and `v` with `V(v)` and tests `z` with `Z(z)`, each condition with its own
  quantifiers, `(u + v + f)_{R ∪ S}` is the series of a point satisfying `W`,
  `(u + f + z)_{R ∪ Q}` that of a test satisfying `Y` and `(v + f + z)_{S ∪ Q}` that of a test
  satisfying `X`, all placed in the symbols of `R`, `S` and `Q`
  (`InterfaceProg.isMap_tensor_iff_execute`), by composition as an execution and staging
  (`InterfaceProg.relabel_sumOfPoints_comp`, `InterfaceProg.relabel_comp_test`,
  `InterfaceProg.relabel_evalLeft_comp`, `InterfaceProg.relabel_evalRight_comp`);
* the parts of Proposition 4.10 proved for the paper's own `Prog`, in one statement
  (`InterfaceProg.slackTensor`).

The paper's proof unfolds both readings to (i) to (iii) by staging; Lean goes through the
currying of the second factor, `Logic.SlackType.isMap_curry_iff`, and the symmetry, a map of
slack types (`Logic.SlackType.isMap_braiding_hom`, `Logic.SlackType.isMap_braiding_inv`), with
the series of `curryRight f` from `Lists/AtOne/Prog/InterfaceCurrying.lean`. An equality of slack
types carries the maps (`Logic.SlackType.isMap_congr_of_eq`, over any category).

Package declarations used: `Logic.Prog`, `Logic.Prog.Hom.series`, `Logic.Prog.comp_def`,
`Logic.Prog.hom_ext`, `Logic.Prog.relabel_comp` (from `ExecutionRules/Category.lean`);
`Logic.ExecutionRules`, `Logic.ExecutionRules.NoLiteralOn`, `Logic.ExecutionRules.execute`,
`Logic.ExecutionRules.execute_add_of_noLiteralOn`, `Logic.ExecutionRules.execute_execute`,
`Logic.ExecutionRules.noLiteralOn_relabel`, `Logic.ExecutionRules.relabel`,
`Logic.ExecutionRules.relabel_injective` (from `ExecutionRules/Rules.lean`);
`InterfaceProg.dualType` (from `Lists/AtOne/Logic/ProgDuals.lean`); `InterfaceProg.inlAt`,
`InterfaceProg.inrAt`, `InterfaceProg.par_dualType_eq_linearHom` (from
`Lists/AtOne/Logic/ProgPars.lean`); `InterfaceProg.dualLeftAt`,
`InterfaceProg.linearHom_slackParUnit`, `InterfaceProg.relabel_evalTest`,
`InterfaceProg.relabel_pointHom`, `InterfaceProg.tensor_tensorUnit` (from
`Lists/AtOne/Logic/ProgSlackTensor.lean`); `InterfaceProg.starAutonomy` (from
`Lists/AtOne/Logic/ProgStarAutonomy.lean`); `InterfaceProg.curryRight`,
`InterfaceProg.fromTensorAt`, `InterfaceProg.intoTensorAt`, `InterfaceProg.ne_tensorAt`,
`InterfaceProg.range_tensorAt`, `InterfaceProg.relabel_curryRight` (from
`Lists/AtOne/Prog/InterfaceCurrying.lean`); `InterfaceProg.elim_empty`, `InterfaceProg.emptyAt`,
`InterfaceProg.pointAt`, `InterfaceProg.relabel_evalLeft`, `InterfaceProg.relabel_evalRight`,
`InterfaceProg.relabel_sumOfPoints`, `InterfaceProg.tensorAt`, `InterfaceProg.testAt` (from
`Lists/AtOne/Prog/InterfaceEvaluations.lean`); `Interface.symbols`, `InterfaceProg`,
`InterfaceProg.dual`, `InterfaceProg.toCalculus` (from `Lists/AtOne/Prog/Interfaces.lean`);
`Logic.SlackType.isMap_curry_iff`, `Logic.SlackType.isMap_tensor_iff`, `Logic.SlackType.linearHom`,
`Logic.SlackType.mem_linearHom_points`, `Logic.evalTest`, `Logic.pointHom` (from
`Types/Currying.lean`); `Logic.SlackType.isMap_braiding_hom`, `Logic.SlackType.isMap_braiding_inv`,
`Logic.SlackType.slackParUnit` (from `Types/Monoidal.lean`); `Logic.SlackType.par` (from
`Types/Par.lean`); `Logic.Focus` (from `Types/Polars.lean`); `Logic.IsDualising` (from
`Types/StarAutonomous.lean`); `Logic.SlackType.tensor`, `Logic.SlackType.tensorUnit`,
`Logic.evalLeft`, `Logic.evalRight`, `Logic.sumOfPoints` (from `Types/Tensor.lean`);
`Logic.SlackType`, `Logic.SlackType.IsMap`, `Logic.SlackType.IsMap.comp`,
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

/-- **Maps into equal slack types**: along an equality `X = Y`, a morphism `g` is a map
`A ⟶ X` exactly when its composite with the identity of the interfaces is a map `A ⟶ Y`. -/
theorem isMap_congr_of_eq {A X Y : SlackType q} (h : X = Y) {g : A.interface ⟶ X.interface}
    {g' : A.interface ⟶ Y.interface}
    (hg : g ≫ eqToHom (congrArg SlackType.interface h) = g') : IsMap A X g ↔ IsMap A Y g' := by
  subst h hg
  simp only [eqToHom_refl, Category.comp_id]

end SlackType

end Contraction.Logic

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory MonoidalClosed Function Set Contraction.Logic
  Contraction.Logic.SlackType

universe u

namespace InterfaceProg

open ExecutionRules

variable {Sym : Type u} {Ω : Type u} [Infinite Sym]

/-- **Condition (i) is an execution**: along placements of the symbols of `R`, `S` and `Q` in
disjoint symbols, the point `(u + v) ≫ f` of `Q` has the series `(u + v + f)_{R ∪ S}`. -/
theorem relabel_sumOfPoints_comp {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) (u : 𝟙_ (InterfaceProg Sym) ⟶ R)
    (v : 𝟙_ (InterfaceProg Sym) ⟶ S) (f : R ⊗ S ⟶ Q) :
    relabel (pointAt jQ) (sumOfPoints u v ≫ f).hom.series =
      execute (Set.range jR ∪ Set.range jS)
        (relabel (pointAt jR) u.hom.series + relabel (pointAt jS) v.hom.series +
          relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series) := by
  rw [InducedCategory.comp_hom, Prog.comp_def, ← range_tensorAt jR jS hRS,
    ← relabel_sumOfPoints jR jS hRS u v]
  exact Prog.relabel_comp (R := toCalculus.obj (𝟙_ (InterfaceProg Sym)))
    (S := toCalculus.obj (R ⊗ S)) (Q := toCalculus.obj Q) emptyAt (tensorAt jR jS hRS) jQ
    (fun a => elim_empty a) (fun a => elim_empty a)
    (fun c b h => ne_tensorAt hRS (fun t a h' => hRQ a t h'.symm)
      (fun t a h' => hSQ a t h'.symm) b c h.symm) (sumOfPoints u v).hom f.hom

/-- A test `z` of `Q` after a morphism `f : R ⊗ S ⟶ Q` has the series `(f + z)_Q`. -/
theorem relabel_comp_test {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) (f : R ⊗ S ⟶ Q)
    (z : Q ⟶ 𝟙_ (InterfaceProg Sym)) :
    relabel (testAt (tensorAt jR jS hRS)) (f ≫ z).hom.series =
      execute (Set.range jQ) (relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series +
        relabel (testAt jQ) z.hom.series) := by
  rw [InducedCategory.comp_hom, Prog.comp_def]
  exact Prog.relabel_comp (R := toCalculus.obj (R ⊗ S)) (S := toCalculus.obj Q)
    (Q := toCalculus.obj (𝟙_ (InterfaceProg Sym))) (tensorAt jR jS hRS) jQ emptyAt
    (fun c b h => ne_tensorAt hRS (fun t a h' => hRQ a t h'.symm)
      (fun t a h' => hSQ a t h'.symm) b c h.symm)
    (fun _ b => elim_empty b) (fun _ b => elim_empty b) f.hom z.hom

/-- **Condition (ii) is an execution**: along placements in disjoint symbols, the test
`z ∘ f ∘ u` of `S`, for a point `u` of `R` and a test `z` of `Q`, has the series
`(u + f + z)_{R ∪ Q}`. -/
theorem relabel_evalLeft_comp {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) (f : R ⊗ S ⟶ Q)
    (z : Q ⟶ 𝟙_ (InterfaceProg Sym)) (u : 𝟙_ (InterfaceProg Sym) ⟶ R) :
    relabel (testAt jS) (evalLeft (f ≫ z) u).hom.series =
      execute (Set.range jR ∪ Set.range jQ)
        (relabel (pointAt jR) u.hom.series +
          relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series +
          relabel (testAt jQ) z.hom.series) := by
  have hu : NoLiteralOn (relabel (pointAt jR) u.hom.series) (Set.range jQ) :=
    noLiteralOn_relabel (by
      rintro (a | a) s _ ⟨b, hb⟩
      exacts [elim_empty a, hRQ a b hb.symm])
  rw [evalLeft, relabel_evalLeft jR jS hRS, relabel_comp_test jR jS jQ hRS hRQ hSQ,
    ← execute_add_of_noLiteralOn _ _ hu, execute_execute, Set.union_comm, add_assoc]

/-- **Condition (iii) is an execution**: along placements in disjoint symbols, the test
`v ∘ (z ∘ f)` of `R`, for a point `v` of `S` and a test `z` of `Q`, has the series
`(v + f + z)_{S ∪ Q}`. -/
theorem relabel_evalRight_comp {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) (f : R ⊗ S ⟶ Q)
    (z : Q ⟶ 𝟙_ (InterfaceProg Sym)) (v : 𝟙_ (InterfaceProg Sym) ⟶ S) :
    relabel (testAt jR) (evalRight (f ≫ z) v).hom.series =
      execute (Set.range jS ∪ Set.range jQ)
        (relabel (pointAt jS) v.hom.series +
          relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series +
          relabel (testAt jQ) z.hom.series) := by
  have hv : NoLiteralOn (relabel (pointAt jS) v.hom.series) (Set.range jQ) :=
    noLiteralOn_relabel (by
      rintro (a | a) s _ ⟨b, hb⟩
      exacts [elim_empty a, hSQ a b hb.symm])
  rw [evalRight, relabel_evalRight jR jS hRS, relabel_comp_test jR jS jQ hRS hRQ hSQ,
    ← execute_add_of_noLiteralOn _ _ hv, execute_execute, Set.union_comm, add_assoc]

omit [Infinite Sym] in
/-- A morphism lies in a set exactly when some morphism of the set has its series, read along
a placement. -/
theorem mem_iff_exists_relabel {X Y : InterfaceProg Sym} (e : X.symbols ⊕ Y.symbols ↪ Ω)
    (W : Set (X ⟶ Y)) (w₀ : X ⟶ Y) :
    w₀ ∈ W ↔ ∃ w ∈ W, relabel e w.hom.series = relabel e w₀.hom.series :=
  ⟨fun h => ⟨w₀, h, rfl⟩, fun ⟨w, hw, he⟩ => by
    rwa [InducedCategory.hom_ext (Prog.hom_ext (relabel_injective e he))] at hw⟩

variable (q : Focus (𝟙_ (InterfaceProg Sym)) (𝟙_ (InterfaceProg Sym)))

/-- **Proposition 4.10(2), conditions (i)–(iii) as executions**. -/
theorem isMap_tensor_iff_execute {A B C : SlackType q} (jR : A.interface.symbols ↪ Ω)
    (jS : B.interface.symbols ↪ Ω) (jQ : C.interface.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b)
    (f : A.interface ⊗ B.interface ⟶ C.interface) :
    IsMap (tensor A B) C f ↔
      (∀ u ∈ A.points, ∀ v ∈ B.points, ∃ w ∈ C.points,
        relabel (pointAt jQ) w.hom.series = execute (Set.range jR ∪ Set.range jS)
          (relabel (pointAt jR) u.hom.series + relabel (pointAt jS) v.hom.series +
            relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series)) ∧
      (∀ u ∈ A.points, ∀ z ∈ C.tests, ∃ y ∈ B.tests,
        relabel (testAt jS) y.hom.series = execute (Set.range jR ∪ Set.range jQ)
          (relabel (pointAt jR) u.hom.series +
            relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series +
            relabel (testAt jQ) z.hom.series)) ∧
      (∀ v ∈ B.points, ∀ z ∈ C.tests, ∃ x ∈ A.tests,
        relabel (testAt jR) x.hom.series = execute (Set.range jS ∪ Set.range jQ)
          (relabel (pointAt jS) v.hom.series +
            relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series +
            relabel (testAt jQ) z.hom.series)) := by
  rw [isMap_tensor_iff]
  refine and_congr (forall₂_congr fun u _ => forall₂_congr fun v _ => ?_)
    (and_congr (forall₂_congr fun u _ => forall₂_congr fun z _ => ?_)
      (forall₂_congr fun v _ => forall₂_congr fun z _ => ?_))
  · rw [mem_iff_exists_relabel (pointAt jQ),
      relabel_sumOfPoints_comp jR jS jQ hRS hRQ hSQ u v f]
    exact Iff.rfl
  · rw [mem_iff_exists_relabel (testAt jS), relabel_evalLeft_comp jR jS jQ hRS hRQ hSQ f z u]
    exact Iff.rfl
  · rw [mem_iff_exists_relabel (testAt jR), relabel_evalRight_comp jR jS jQ hRS hRQ hSQ f z v]
    exact Iff.rfl

/-- **Proposition 4.10(2), in the paper's factor**. -/
theorem isMap_par_curryRight_iff {A B C : SlackType q}
    (f : A.interface ⊗ B.interface ⟶ C.interface) :
    IsMap A (SlackType.par (dualType q B) C) (curryRight f) ↔ IsMap (tensor A B) C f := by
  rw [isMap_congr_of_eq (par_dualType_eq_linearHom q B C) (g' := curryRight f)
    (Category.comp_id _)]
  change IsMap A (linearHom B C) (curry ((β_ B.interface A.interface).hom ≫ f)) ↔ _
  rw [isMap_curry_iff]
  exact ⟨fun h => by simpa using (isMap_braiding_inv B A).comp h,
    (isMap_braiding_hom B A).comp⟩

/-- **Proposition 4.10(2), as predicates on the series**. -/
theorem isMap_tensor_iff_isMap_par {A B C : SlackType q} (jR : A.interface.symbols ↪ Ω)
    (jS : B.interface.symbols ↪ Ω) (jQ : C.interface.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b)
    (f : A.interface ⊗ B.interface ⟶ C.interface)
    (g : A.interface ⟶ (SlackType.par (dualType q B) C).interface)
    (h : relabel (intoTensorAt (S := B.interface.dual) jR jS jQ hRS hRQ hSQ) g.hom.series =
      relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series) :
    IsMap (tensor A B) C f ↔ IsMap A (SlackType.par (dualType q B) C) g := by
  obtain rfl : g = curryRight f := InducedCategory.hom_ext (Prog.hom_ext (relabel_injective _
    (h.trans (relabel_curryRight jR jS jQ hRS hRQ hSQ f).symm)))
  exact (isMap_par_curryRight_iff q f).symm

/-- **Proposition 4.10** (Paper III at main 2edd31c7, LOG-037) for the paper's own `Prog`, with
its par and its duals: (1) `A* ⅋s B` is the internal hom, whose points are the maps `A ⟶ B`, each
with the series of the morphism that it names, placed in the symbols of `R` and `S`, and whose
test `u + y` has the series `u + y`; (2) currying, `C(A ⊗s B, C) = C(A, B* ⅋s C)` as predicates
on the series, placed in the symbols of `R`, `S` and `Q`, and the conditions (i) to (iii) as
executions; (3) `A ⊗s 1s = A`; and in (4), `⊥s` is dualising and the internal hom from `A` to
`⊥s` is `A*`, the rest of (4) being `Contraction.Logic.SlackType.starAutonomy` at
`isDualising_unit`. -/
theorem slackTensor :
    (∀ A B : SlackType q, SlackType.par (dualType q A) B = linearHom A B) ∧
    (∀ {A B : SlackType q} (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom A.interface).obj B.interface),
      g ∈ (linearHom A B).points ↔ IsMap A B (pointHom g)) ∧
    (∀ {R S : InterfaceProg Sym} (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj S),
      relabel (pointAt (dualLeftAt R S)) g.hom.series = (pointHom g).hom.series) ∧
    (∀ {R S : InterfaceProg Sym} (u : 𝟙_ (InterfaceProg Sym) ⟶ R)
      (y : S ⟶ 𝟙_ (InterfaceProg Sym)),
      relabel (testAt (dualLeftAt R S)) (evalTest (S := S) u y).hom.series =
        relabel (pointAt (inlAt R S)) u.hom.series +
          relabel (testAt (inrAt R S)) y.hom.series) ∧
    (∀ {R S Q : InterfaceProg Sym} {Ω : Type u} (jR : R.symbols ↪ Ω) (jS : S.symbols ↪ Ω)
      (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b) (hRQ : ∀ a b, jR a ≠ jQ b)
      (hSQ : ∀ a b, jS a ≠ jQ b) (f : R ⊗ S ⟶ Q),
      relabel (intoTensorAt (S := S.dual) jR jS jQ hRS hRQ hSQ) (curryRight f).hom.series =
        relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series) ∧
    (∀ {A B C : SlackType q} {Ω : Type u} (jR : A.interface.symbols ↪ Ω)
      (jS : B.interface.symbols ↪ Ω) (jQ : C.interface.symbols ↪ Ω)
      (hRS : ∀ a b, jR a ≠ jS b) (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b)
      (f : A.interface ⊗ B.interface ⟶ C.interface)
      (g : A.interface ⟶ (SlackType.par (dualType q B) C).interface),
      relabel (intoTensorAt (S := B.interface.dual) jR jS jQ hRS hRQ hSQ) g.hom.series =
          relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series →
        (IsMap (tensor A B) C f ↔ IsMap A (SlackType.par (dualType q B) C) g)) ∧
    (∀ {A B C : SlackType q} {Ω : Type u} (jR : A.interface.symbols ↪ Ω)
      (jS : B.interface.symbols ↪ Ω) (jQ : C.interface.symbols ↪ Ω)
      (hRS : ∀ a b, jR a ≠ jS b) (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b)
      (f : A.interface ⊗ B.interface ⟶ C.interface),
      IsMap (tensor A B) C f ↔
        (∀ u ∈ A.points, ∀ v ∈ B.points, ∃ w ∈ C.points,
          relabel (pointAt jQ) w.hom.series = execute (Set.range jR ∪ Set.range jS)
            (relabel (pointAt jR) u.hom.series + relabel (pointAt jS) v.hom.series +
              relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series)) ∧
        (∀ u ∈ A.points, ∀ z ∈ C.tests, ∃ y ∈ B.tests,
          relabel (testAt jS) y.hom.series = execute (Set.range jR ∪ Set.range jQ)
            (relabel (pointAt jR) u.hom.series +
              relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series +
              relabel (testAt jQ) z.hom.series)) ∧
        (∀ v ∈ B.points, ∀ z ∈ C.tests, ∃ x ∈ A.tests,
          relabel (testAt jR) x.hom.series = execute (Set.range jS ∪ Set.range jQ)
            (relabel (pointAt jS) v.hom.series +
              relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series +
              relabel (testAt jQ) z.hom.series))) ∧
    (∀ A : SlackType q, SlackType.tensor A (SlackType.tensorUnit q) = A) ∧
    IsDualising (slackParUnit q) ∧
    (∀ A : SlackType q, linearHom A (slackParUnit q) = dualType q A) :=
  ⟨par_dualType_eq_linearHom q, fun _ => mem_linearHom_points, relabel_pointHom,
    relabel_evalTest, fun jR jS jQ hRS hRQ hSQ f => relabel_curryRight jR jS jQ hRS hRQ hSQ f,
    fun jR jS jQ hRS hRQ hSQ f g h => isMap_tensor_iff_isMap_par q jR jS jQ hRS hRQ hSQ f g h,
    fun jR jS jQ hRS hRQ hSQ f => isMap_tensor_iff_execute q jR jS jQ hRS hRQ hSQ f,
    tensor_tensorUnit q, (starAutonomy q).1, linearHom_slackParUnit q⟩

end InterfaceProg

end Contraction.AtOne
