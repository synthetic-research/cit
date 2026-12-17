import TranscendentalSyntaxMathlib.ExecutionRules.Scalars
import TranscendentalSyntaxMathlib.Types.Currying
import TranscendentalSyntaxMathlib.Types.Intervals
import TranscendentalSyntaxMathlib.Types.Par

/-!
# Prog carries types

Paper III (Logic) at main bf83d994, Sections 3 and 4, for the category `Prog` of
`TranscendentalSyntaxMathlib/ExecutionRules/` over any model `Series` of the rules of execution
(`ExecutionRules`). The modules of `TranscendentalSyntaxMathlib/Types/` state Sections 3 and 4 for
any category with a focus. `Prog` with a focus on its scalars is an instance; this module sets it
up, proves the facts about the scalars that every model of the rules gives, and restates the main
results of `Types/` for `Prog`.

**The instance.** The category is `Prog Series`; the objects `I` and `K` of `Types/` are both the
interface without ports, `𝟙_ (Prog Series)`; a focus is a predicate on the scalars `I ⟶ I`
(Definition 3.2, LOG-015), that is, on the series over no symbols (`Prog.focusOf`,
`Prog.focusEquiv`). The points of `R` are the morphisms `I ⟶ R`, its tests the morphisms `R ⟶ I`,
and the outcome of `u` against `x` is `u ≫ x`, as in `Types/`.

**Scalars in every model** (Lemma 2.13, LOG-013, the parts that the rules give):
* every interface has the point and the test with the series `0` (`Prog.zeroHom`), as `0` lies on
  every interface;
* a scalar composed with a morphism adds to it (`Prog.scalar_comp`, `Prog.comp_scalar`), so
  `x ∘ (u + s) = x ∘ u + s` (`Prog.addScalar_comp_test`), Lemma 2.13(3);
* scalars commute (`Prog.scalar_comp_comm`, of `ExecutionRules/Scalars.lean`), so a scalar that
  absorbs on one side absorbs on both (`Prog.comp_absorbing`).

**Proposition 3.14(1)** (LOG-027), over any model with a scalar `z` that absorbs every scalar
(Paper III's `s_∞`, Lemma 2.13(2)): `q` rejects `z` exactly when `false` is closed on the points of
some interface, exactly when it is closed on the points and the tests of every interface
(`Prog.tfae_isClosed_empty`). Only the absorbing scalar and the zero point and test of every
interface are used, not the vacuum, Lemma 2.13(4).

**The main results of `Types/` for `Prog`:**
* Theorem 4.2 (adjoints, LOG-029): `Prog.isInterval_allTests_iff`,
  `Prog.isInterval_allPoints_iff`, and the adjunctions `Prog.intervalAllTestsAdjunction`,
  `Prog.intervalAllPointsAdjunction`, `Prog.tightAllTestsAdjunction`,
  `Prog.tightAllPointsAdjunction`, whose hypothesis that `false` be closed on the points and the
  tests of every interface is discharged by Proposition 3.14(1);
* Theorem 4.3(1) and (4) (interval representation, LOG-030): `Prog.intervalTypeEquivPairs`,
  `Prog.intervalTypeEquivConcepts`, `Prog.tightTypeEquivConcepts`;
* Theorem 4.11 (interval formulas, LOG-038): (1) `Prog.intervalTensor_eq_ival`,
  `Prog.intervalPar_eq_ival`; (2) and (3) with the monoidal closed structure that the left duals of
  `Prog` give (`Prog.monoidalClosed`): `Prog.setOf_isMap_eq`,
  `Prog.isMap_curry_iff_intervalTensor`;
* Proposition 4.16 (units, LOG-043), first sentence: `Prog.intervalUnit_eq_ival_absorbed`,
  `Prog.parUnit_eq_ival`.

It uses the core's `TranscendentalSyntax.Sign` through `Prog`, and of this package: `Prog`,
`Prog.Hom`, `Prog.unit`, `Prog.Hom.addScalar`, `Prog.addScalar_comp`, `Prog.comp_addScalar`,
`Prog.scalar_comp_comm`, `Prog.id_unit_series` and `ExecutionRules.liesOn_zero`
(`ExecutionRules/`); `Focus`, `CompatibleType`, `IntervalType`, `TightType` and their theorems
named above (`Types/`).
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory MonoidalClosed Set ExecutionRules CompatibleType
open Function (Embedding)

universe u v

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]

/-! ### The instance -/

/-- The focus on the scalars of `Prog` given by a predicate `p` on the series over no symbols
(Paper III (Logic) at main bf83d994, Definition 3.2, LOG-015): a scalar passes when its series
satisfies `p`. -/
def focusOf (p : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) → Prop) :
    Focus (𝟙_ (Prog Series)) (𝟙_ (Prog Series)) :=
  fun s => p (Hom.series s)

/-- Every focus on the scalars of `Prog` is a predicate on the series over no symbols. -/
def focusEquiv :
    (Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) → Prop) ≃
      Focus (𝟙_ (Prog Series)) (𝟙_ (Prog Series)) where
  toFun := focusOf
  invFun q σ := q ⟨σ, fun a => by rcases a with a | a <;> exact PEmpty.elim a⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Scalars in every model -/

/-- The morphism `R → S` with the series `0`, which lies on every interface: every interface has
the point `zeroHom I R` and the test `zeroHom R I`. -/
def zeroHom (R S : Prog Series) : R ⟶ S := ⟨0, liesOn_zero _⟩

@[simp] theorem zeroHom_series (R S : Prog Series) : (zeroHom R S).series = 0 := rfl

variable {R : Prog Series}

/-- The scalar `s` is the identity of `I` plus `s`. -/
theorem id_addScalar (s : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)) :
    Hom.addScalar (𝟙 (𝟙_ (Prog Series))) s = s := by
  ext1
  rw [Hom.addScalar_series,
    show Hom.series (𝟙 (𝟙_ (Prog Series))) = 0 from id_unit_series, zero_add]
  exact (relabel_congr (e' := Embedding.refl _) (fun a => isEmptyElim a) _).trans
    (relabel_refl _)

/-- **A scalar composed with a point adds to it** (Paper III (Logic) at main bf83d994,
Lemma 2.13(3), LOG-013): `u ∘ s = u + s` for a morphism `u : I → R`. -/
theorem scalar_comp (s : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)) (u : 𝟙_ (Prog Series) ⟶ R) :
    s ≫ u = Hom.addScalar u s :=
  calc s ≫ u = Hom.addScalar (𝟙 (𝟙_ (Prog Series))) s ≫ u := by rw [id_addScalar]
    _ = Hom.addScalar u s := by rw [addScalar_comp, Category.id_comp]

/-- **A test composed with a scalar adds to it** (Lemma 2.13(3), LOG-013): `s ∘ x = x + s` for a
morphism `x : R → I`. -/
theorem comp_scalar (x : R ⟶ 𝟙_ (Prog Series)) (s : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)) :
    x ≫ s = Hom.addScalar x s :=
  calc x ≫ s = x ≫ Hom.addScalar (𝟙 (𝟙_ (Prog Series))) s := by rw [id_addScalar]
    _ = Hom.addScalar x s := by rw [comp_addScalar, Category.comp_id]

/-- **Lemma 2.13(3)** (Paper III (Logic) at main bf83d994, LOG-013), its last claim:
`x ∘ (u + s) = x ∘ u + s` for a point `u` and a test `x` of `R`. -/
theorem addScalar_comp_test (u : 𝟙_ (Prog Series) ⟶ R)
    (s : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)) (x : R ⟶ 𝟙_ (Prog Series)) :
    Hom.addScalar u s ≫ x = (u ≫ x) ≫ s := by
  rw [addScalar_comp, comp_scalar]

/-- In `Prog` a scalar that absorbs every scalar on one side absorbs on both, as scalars commute. -/
theorem comp_absorbing {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)} (hz : ∀ s, z ≫ s = z)
    (s : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)) : s ≫ z = z :=
  (scalar_comp_comm s z).trans (hz s)

/-! ### Proposition 3.14(1) and Theorem 4.2 -/

variable (q : Focus (𝟙_ (Prog Series)) (𝟙_ (Prog Series)))

/-- **Theorem 4.2(1)** (Paper III (Logic) at main bf83d994, LOG-029) for `Prog`, over any model of
the rules with a scalar `z` that absorbs every scalar: `L(R) = (R, false, true)` is an interval
type exactly when `q` rejects `z`. -/
theorem isInterval_allTests_iff {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)}
    (hz : ∀ s, z ≫ s = z) (R : Prog Series) : IsInterval q (allTests q R) ↔ ¬ q z :=
  allTests_isInterval_iff_of_absorbing hz (comp_absorbing hz) (zeroHom _ R) (zeroHom R _)

/-- **Theorem 4.2(1)** for `Prog`: `G(R) = (R, true, false)` is an interval type exactly when `q`
rejects an absorbing scalar `z`. -/
theorem isInterval_allPoints_iff {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)}
    (hz : ∀ s, z ≫ s = z) (R : Prog Series) : IsInterval q (allPoints q R) ↔ ¬ q z :=
  allPoints_isInterval_iff_of_absorbing hz (comp_absorbing hz) (zeroHom _ R) (zeroHom R _)

/-- **Proposition 3.14(1)**, the direction used by Theorem 4.2: if `q` rejects a scalar `z` that
absorbs every scalar, `false` is closed on the points and on the tests of every interface. -/
theorem isClosed_empty_of_not {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)} (hz : ∀ s, z ≫ s = z)
    (hqz : ¬ q z) (R : Prog Series) :
    q.IsClosed (∅ : Set (𝟙_ (Prog Series) ⟶ R)) ∧
      q.IsTestClosed (∅ : Set (R ⟶ 𝟙_ (Prog Series))) :=
  ⟨allTests_isInterval_iff.1 ((isInterval_allTests_iff q hz R).2 hqz),
    allPoints_isInterval_iff.1 ((isInterval_allPoints_iff q hz R).2 hqz)⟩

/-- **Proposition 3.14(1)** (Paper III (Logic) at main bf83d994, LOG-027), over any model of the
rules with a scalar `z` that absorbs every scalar (Paper III's `s_∞`): these are equivalent: `q`
rejects `z`; `false` is closed on the points of some interface; `false` is closed on the points
and on the tests of every interface. Only `z` and the zero point and test of every interface are
used. -/
theorem tfae_isClosed_empty {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)} (hz : ∀ s, z ≫ s = z) :
    List.TFAE [¬ q z, ∃ R : Prog Series, q.IsClosed (∅ : Set (𝟙_ (Prog Series) ⟶ R)),
      ∀ R : Prog Series, q.IsClosed (∅ : Set (𝟙_ (Prog Series) ⟶ R)) ∧
        q.IsTestClosed (∅ : Set (R ⟶ 𝟙_ (Prog Series)))] := by
  tfae_have 1 → 3 := isClosed_empty_of_not q hz
  tfae_have 3 → 2 := fun h => ⟨𝟙_ (Prog Series), (h _).1⟩
  tfae_have 2 → 1 := fun ⟨R, h⟩ =>
    (isInterval_allTests_iff q hz R).1 (allTests_isInterval_iff.2 h)
  tfae_finish

/-- **Proposition 3.14(1)**: if `q` rejects an absorbing scalar, no point of an interface passes
every test, `pol(true) = false`. -/
theorem testPolar_univ_eq_empty {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)}
    (hz : ∀ s, z ≫ s = z) (hqz : ¬ q z) (R : Prog Series) :
    q.testPolar (univ : Set (R ⟶ 𝟙_ (Prog Series))) = ∅ :=
  isClosed_empty_iff.1 (isClosed_empty_of_not q hz hqz R).1

/-- **Theorem 4.2(3)** (Paper III (Logic) at main bf83d994, LOG-029) for `Prog`: if `q` rejects a
scalar `z` that absorbs every scalar, then `L ⊣ U` on interval types. -/
noncomputable def intervalAllTestsAdjunction {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)} (hz : ∀ s, z ≫ s = z)
    (hqz : ¬ q z) :=
  IntervalType.allTestsAdjunction q fun R => (isClosed_empty_of_not q hz hqz R).1

/-- **Theorem 4.2(3)** for `Prog`: if `q` rejects an absorbing scalar, then `U ⊣ G` on interval
types. -/
noncomputable def intervalAllPointsAdjunction {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)} (hz : ∀ s, z ≫ s = z)
    (hqz : ¬ q z) :=
  IntervalType.allPointsAdjunction q fun R => (isClosed_empty_of_not q hz hqz R).2

/-- **Theorem 4.2(3)** for `Prog`: if `q` rejects an absorbing scalar, then `L ⊣ U` on tight
types. -/
noncomputable def tightAllTestsAdjunction {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)} (hz : ∀ s, z ≫ s = z)
    (hqz : ¬ q z) :=
  TightType.allTestsAdjunction q fun R => (isClosed_empty_of_not q hz hqz R).1

/-- **Theorem 4.2(3)** for `Prog`: if `q` rejects an absorbing scalar, then `U ⊣ G` on tight
types. -/
noncomputable def tightAllPointsAdjunction {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)} (hz : ∀ s, z ≫ s = z)
    (hqz : ¬ q z) :=
  TightType.allPointsAdjunction q fun R => (isClosed_empty_of_not q hz hqz R).2

/-! ### Theorem 4.3: the interval representation -/

/-- **Theorem 4.3(1)** (Paper III (Logic) at main bf83d994, LOG-030) for `Prog`: the interval
types on `R` are the pairs `U ≤ U'` of closed predicates on the points of `R`. -/
noncomputable def intervalTypeEquivPairs : IntervalType q ≃
    Σ R : Prog Series, {p : Set (𝟙_ (Prog Series) ⟶ R) × Set (𝟙_ (Prog Series) ⟶ R) //
      q.IsClosed p.1 ∧ q.IsClosed p.2 ∧ p.1 ⊆ p.2} :=
  IntervalType.equivPairs q

/-- **Theorem 4.3(1)** for `Prog`: the interval types on `R` are the intervals of the lattice of
formal concepts of the orthogonality relation on `R`. -/
noncomputable def intervalTypeEquivConcepts : IntervalType q ≃
    Σ R : Prog Series, {p : q.ClosedPredicates R × q.ClosedPredicates R // p.1 ≤ p.2} :=
  IntervalType.equivConcepts q

/-- **Theorem 4.3(4)** for `Prog`: the tight types on `R` are the formal concepts of the
orthogonality relation on `R`. -/
noncomputable def tightTypeEquivConcepts : TightType q ≃ Σ R : Prog Series, q.ClosedPredicates R :=
  TightType.equivConcepts q

/-! ### Theorem 4.11: the interval formulas -/

variable {q}

/-- **Theorem 4.11(1)** (Paper III (Logic) at main bf83d994, LOG-038) for `Prog`:
`A ⊗ B = ⟨U ⊗ V, (U ⊗ V') ∨ (U' ⊗ V)⟩`, with `U' = pol(X)` and `V' = pol(Y)`. -/
theorem intervalTensor_eq_ival {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) :
    intervalTensor A B = ival q (q.tensor A.points B.points)
      (q.closure (q.tensor A.points (q.testPolar B.tests) ∪
        q.tensor (q.testPolar A.tests) B.points))
      ((q.tensor_mono subset_rfl B.compatible).trans
        ((subset_union_left).trans (q.subset_closure _))) :=
  CompatibleType.intervalTensor_eq_ival hX hY

/-- **Theorem 4.11(1)** for the par in `Prog`: `A ⅋ B = ⟨(U ⅋ V') ∧ (U' ⅋ V), U' ⅋ V'⟩` for interval
types `A = ⟨U, U'⟩` and `B = ⟨V, V'⟩`. -/
theorem intervalPar_eq_ival {A B : CompatibleType q} (hA : IsInterval q A)
    (hB : IsInterval q B) :
    intervalPar A B =
      ival q (q.par A.points (q.testPolar B.tests) ∩ q.par (q.testPolar A.tests) B.points)
        (q.par (q.testPolar A.tests) (q.testPolar B.tests))
        (inter_subset_left.trans (q.par_mono A.compatible subset_rfl)) :=
  CompatibleType.intervalPar_eq_ival hA hB

/-- **Proposition 4.16** (Paper III (Logic) at main bf83d994, LOG-043), first sentence, for
`Prog`: the unit of interval and tight types is `⟨Stab(q), Stab(q)⟩` at every focus. -/
theorem intervalUnit_eq_ival_absorbed :
    intervalUnit q = ival q q.absorbed q.absorbed subset_rfl :=
  CompatibleType.intervalUnit_eq_ival_absorbed

/-- **Proposition 4.16**, first sentence, for `Prog`: the unit of the par is `⟨q, q⟩`. -/
theorem parUnit_eq_ival : parUnit q = ival q q.accepted q.accepted subset_rfl :=
  CompatibleType.parUnit_eq_ival

/-- `Prog` is monoidal closed, by its left duals: the internal hom from `R` to `S` is `ᘁR ⊗ S`
(Paper III's `R* ⊗ S`, Theorem 2.8, LOG-008). -/
@[instance_reducible]
noncomputable def monoidalClosed : MonoidalClosed (Prog Series) :=
  monoidalClosedOfLeftRigidCategory _

attribute [local instance] monoidalClosed

/-- **Theorem 4.11(2)** (Paper III (Logic) at main bf83d994, LOG-038) for `Prog`: the maps
`A ⟶ B` from a type with closed tests `X` to one with closed points `V` are the closed predicate
`pol(U + pol(V)) ∧ pol(pol(X) + Y)` on the points of `R* ⊗ S`. -/
theorem setOf_isMap_eq {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hV : q.IsClosed B.points) :
    {g : 𝟙_ (Prog Series) ⟶ (ihom A.interface).obj B.interface | IsMap A B (pointHom g)} =
      q.testPolar (image2 evalTest A.points (q.polar B.points) ∪
        image2 evalTest (q.testPolar A.tests) B.tests) :=
  CompatibleType.setOf_isMap_eq hX hV

/-- **Theorem 4.11(3)** for `Prog`, currying for interval types: `I(A ⊗ B, D) = I(B, A ⊸ D)`
through `curry`, when `B` has closed tests and `D` closed points. -/
theorem isMap_curry_iff_intervalTensor {A B D : CompatibleType q}
    (hY : q.IsTestClosed B.tests) (hW : q.IsClosed D.points)
    (f : A.interface ⊗ B.interface ⟶ D.interface) :
    IsMap B (intervalHom A D) (curry f) ↔ IsMap (intervalTensor A B) D f :=
  CompatibleType.isMap_curry_iff_intervalTensor hY hW f

end Prog

end Contraction.Logic
