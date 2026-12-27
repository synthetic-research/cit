import Mathlib.Algebra.MonoidAlgebra.MapDomain
import TranscendentalSyntaxMathlib.ContractionSystems.AveragedValues

/-!
# Base change of a linear contraction system

Paper II (Algebra) at main 67ceca11: the marks in `k[τ]` of Definition 3.7, *Contraction operator*
(ALG-015), and Proposition 3.14, *Matching identity* (ALG-021), for such marks. Definition 3.7 gives
every complementary pair a mark in the field `k` or a polynomial in formal parameters `τ`, and
`D_m [C] = ∑_P m(P) [C/P]` then has its coefficients in `k[τ]`. A linear contraction system is over
a field, and `k[τ]` lies in its field of fractions `k(τ)`; so the coefficients are read here in a
field `L` that contains `k`, the configuration algebra `Λ(𝕂)` with its coefficients in `L`.

* `baseChange L`: the system `𝕂_L` with the types, configurations, positions, transports and
  products of `𝕂`, and its contractions, with their coefficients read in `L`.
* `TypesKept.baseChange`, `Natural.baseChange`, `Local.baseChange`, `Staged.baseChange` and
  `Unitary.baseChange`: (C1)–(C4) and (U) carry over from `𝕂` to `𝕂_L`.
* `classAlgebraMap L`: the map `Λ(𝕂) → Λ(𝕂_L)` that reads the coefficients in `L`, injective
  (`classAlgebraMap_injective`), with `classAlgebraMap_single` and `toClassAlgebra_mapRange`; when
  there are infinitely many positions it is a ring homomorphism, `classAlgebraRingHom L`.
* `averagedValue_baseChange`: the averaged value `val(C, N)` of `𝕂_L` is that of `𝕂`, read in `L`.
* `inv_factorial_smul_classWeighted_pow_baseChange` and `locExp_classWeighted_single_baseChange`:
  **Proposition 3.14** for marks in `L`: under (C1) and the standing axiom (C2) of `𝕂`,
  `D_m^k [C] / k! = ∑_{|N| = k} m(N) val(C, N)` and `e^{D_m} [C] = ∑_N m(N) val(C, N)` in
  `Λ(𝕂_L)`, with `D_m` the operator of `𝕂_L` and `val(C, N)` that of `𝕂`.
* `locExp_classWeighted_single_polynomial`: the case of marks in `k[τ] = MvPolynomial ι k`, read in
  `k(τ) = FractionRing (MvPolynomial ι k)`.

The paper's displays for marks in `k[τ]` lie in `Λ(𝕂)[τ]`. Their passage from `Λ(𝕂_{k(τ)})`, by
the coefficient map along `k[τ] → k(τ)`, which is injective and commutes with `D_m`, is in
`ContractionSystems/PolynomialMarks.lean`.

The package declarations used are `LinearContractionSystem` with its field `positions_contract`,
and with `TypesKept`, `Natural`, `Local`, `Staged`, `Unitary`, `contractLinear`, `contractList` and
`contractList_cons` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`);
`Classes`, `ClassAlgebra`, `toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `classWeighted`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`); `edge`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `locExp`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`); and `averagedContraction`,
`averagedValue`, `matchings`, `markProd`, `inv_factorial_smul_classWeighted_pow` and
`locExp_classWeighted_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/AveragedValues.lean`). No core declaration is
used.
-/

namespace Contraction

open Finset

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)
  (L : Type*) [Field L] [Algebra k L]

/-! ## The base change and its axioms -/

/-- **The base change** `𝕂_L` of a linear contraction system to a field `L` that contains `k`: the
types, configurations, positions, transports and products of `𝕂`, and its contractions, with their
coefficients read in `L`. For marks in `k[τ]` (Definition 3.7, ALG-015), `L` is the field of
fractions `k(τ)`. -/
noncomputable def baseChange : LinearContractionSystem L Sym Ty Pos Conf :=
  { K with
    contract := fun C N => Finsupp.mapRange (algebraMap k L) (map_zero _) (K.contract C N)
    positions_contract := fun hN D hD =>
      K.positions_contract hN D (Finsupp.support_mapRange hD) }

theorem baseChange_contract (C : Conf) (N : Finset (Sym2 Pos)) :
    (K.baseChange L).contract C N =
      Finsupp.mapRange (algebraMap k L) (map_zero _) (K.contract C N) :=
  rfl

variable {K L}

/-- **(C1)** carries over to the base change. -/
theorem TypesKept.baseChange (h1 : K.TypesKept) : (K.baseChange L).TypesKept :=
  fun _ _ hN D hD => h1 hN D (Finsupp.support_mapRange (hf := map_zero (algebraMap k L)) hD)

/-- **(C2)** carries over to the base change. -/
theorem Natural.baseChange (h2 : K.Natural) : (K.baseChange L).Natural := fun π _ _ hN =>
  (congrArg (Finsupp.mapRange (algebraMap k L) (map_zero _)) (h2 π hN)).trans
    (Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)).symm

/-- **(C3)** carries over to the base change. -/
theorem Local.baseChange (h3 : K.Local) : (K.baseChange L).Local := fun _ _ _ hd hN =>
  (congrArg (Finsupp.mapRange (algebraMap k L) (map_zero _)) (h3 hd hN)).trans
    (Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)).symm

/-- **(C4)** carries over to the base change. -/
theorem Staged.baseChange (h4 : K.Staged) : (K.baseChange L).Staged := by
  refine ⟨fun C => ?_, fun C N N' hd hN => ?_⟩
  · rw [baseChange_contract, h4.1 C, Finsupp.mapRange_single, map_one]
  · simp only [baseChange_contract]
    rw [h4.2 hd hN, Finsupp.sum_mapRange_index (h := fun D (b : L) =>
      b • Finsupp.mapRange (algebraMap k L) (map_zero _) (K.contract D N')) fun _ => zero_smul _ _]
    ext D
    simp only [Finsupp.mapRange_apply, Finsupp.sum, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, map_sum, map_mul]

/-- **(U)** carries over to the base change. -/
theorem Unitary.baseChange (hU : K.Unitary) : (K.baseChange L).Unitary := fun _ _ hN => by
  rcases hU hN with h | ⟨D, hD⟩
  · exact Or.inl (by rw [baseChange_contract, h, Finsupp.mapRange_zero])
  · exact Or.inr ⟨D, by rw [baseChange_contract, hD, Finsupp.mapRange_single, map_one]⟩

/-! ## The class algebra -/

variable (K L)

/-- The map `Λ(𝕂) → Λ(𝕂_L)` that reads the coefficients in `L`: the classes of `𝕂_L` are those of
`𝕂`. -/
noncomputable def classAlgebraMap : K.ClassAlgebra →ₗ[k] (K.baseChange L).ClassAlgebra where
  toFun x := MonoidAlgebra.map (algebraMap k L).toAddMonoidHom x
  map_add' := MonoidAlgebra.map_add _
  map_smul' c x := by
    change MonoidAlgebra.map (M := K.Classes) (algebraMap k L).toAddMonoidHom (c • x) =
      c • MonoidAlgebra.map (M := K.Classes) (algebraMap k L).toAddMonoidHom x
    ext a
    simp [Algebra.smul_def]

/-- The class map reads the coefficient of a class in `L`: `a [x]` goes to `a [x]`, with `a` read
in `L`. -/
theorem classAlgebraMap_single (x : K.Classes) (a : k) :
    K.classAlgebraMap L (MonoidAlgebra.single x a) = MonoidAlgebra.single x (algebraMap k L a) :=
  MonoidAlgebra.map_single _ _ _

/-- **The class map is injective**: reading the coefficients in `L` loses nothing, since the map
`k → L` is injective. So `Λ(𝕂)` embeds in `Λ(𝕂_L)`, each class going to the same class. -/
theorem classAlgebraMap_injective : Function.Injective (K.classAlgebraMap L) :=
  MonoidAlgebra.map_injective _ (algebraMap k L).injective

/-- The class map of `𝕂_L` on a formal combination with its coefficients read in `L` is the class
map of `𝕂`, read in `L`. -/
theorem toClassAlgebra_mapRange (w : Conf →₀ k) :
    (K.baseChange L).toClassAlgebra (Finsupp.mapRange (algebraMap k L) (map_zero _) w) =
      K.classAlgebraMap L (K.toClassAlgebra w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hv, hw, map_add, map_add]
  | single C a =>
    rw [Finsupp.mapRange_single, toClassAlgebra_single, toClassAlgebra_single,
      classAlgebraMap_single]
    rfl

/-- The class `[C]` of `𝕂_L` is the class `[C]` of `𝕂`. -/
theorem toClassAlgebra_baseChange_single (C : Conf) :
    (K.baseChange L).toClassAlgebra (Finsupp.single C 1) =
      K.classAlgebraMap L (K.toClassAlgebra (Finsupp.single C 1)) := by
  rw [← toClassAlgebra_mapRange, Finsupp.mapRange_single, map_one]

/-- With infinitely many positions, `Λ(𝕂) → Λ(𝕂_L)` is a ring homomorphism. -/
noncomputable def classAlgebraRingHom [Infinite Pos] :
    K.ClassAlgebra →+* (K.baseChange L).ClassAlgebra :=
  MonoidAlgebra.mapRingHom K.Classes (algebraMap k L)

/-- The ring homomorphism `Λ(𝕂) → Λ(𝕂_L)` is the class map. -/
theorem classAlgebraRingHom_apply [Infinite Pos] (x : K.ClassAlgebra) :
    K.classAlgebraRingHom L x = K.classAlgebraMap L x :=
  rfl

/-! ## Averaged values -/

theorem contractLinear_mapRange (N : Finset (Sym2 Pos)) (w : Conf →₀ k) :
    (K.baseChange L).contractLinear N (Finsupp.mapRange (algebraMap k L) (map_zero _) w) =
      Finsupp.mapRange (algebraMap k L) (map_zero _) (K.contractLinear N w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hv, hw, map_add,
      Finsupp.mapRange_add (map_add _)]
  | single C a =>
    rw [Finsupp.mapRange_single, contractLinear, contractLinear,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, baseChange_contract]
    ext D
    simp [Finsupp.mapRange_apply, map_mul, Algebra.smul_def]

theorem contractList_mapRange :
    ∀ (l : List (Sym2 Pos)) (w : Conf →₀ k),
      (K.baseChange L).contractList l (Finsupp.mapRange (algebraMap k L) (map_zero _) w) =
        Finsupp.mapRange (algebraMap k L) (map_zero _) (K.contractList l w)
  | [], w => rfl
  | P :: l, w => by
    rw [contractList_cons, contractList_cons, LinearMap.comp_apply, LinearMap.comp_apply,
      contractLinear_mapRange, contractList_mapRange l]

theorem averagedContraction_mapRange (N : Finset (Sym2 Pos)) (w : Conf →₀ k) :
    (K.baseChange L).averagedContraction N (Finsupp.mapRange (algebraMap k L) (map_zero _) w) =
      Finsupp.mapRange (algebraMap k L) (map_zero _) (K.averagedContraction N w) := by
  rw [averagedContraction, averagedContraction, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [contractList_mapRange]
  ext D
  simp [Finsupp.mapRange_apply, map_sum, map_inv₀, map_natCast]

/-- **The averaged value** `val(C, N)` of `𝕂_L` is that of `𝕂`, read in `L`. -/
theorem averagedValue_baseChange (C : Conf) (N : Finset (Sym2 Pos)) :
    (K.baseChange L).averagedValue C N = K.classAlgebraMap L (K.averagedValue C N) := by
  rw [averagedValue, averagedValue, ← toClassAlgebra_mapRange, ← averagedContraction_mapRange,
    Finsupp.mapRange_single, map_one]

/-! ## The matching identity for marks in `L` -/

variable {K L}

/-- **Proposition 3.14**, *Matching identity* (ALG-021), for marks in a field `L` that contains `k`:
under (C1) and the standing axiom (C2), `D_m^n [C] / n! = ∑_{|N| = n} m(N) val(C, N)` in `Λ(𝕂_L)`,
with `D_m` the operator of the base change and `val(C, N)` the averaged value of `𝕂`. -/
theorem inv_factorial_smul_classWeighted_pow_baseChange (h1 : K.TypesKept) (h2 : K.Natural)
    (m : Sym2 Ty → L) (n : ℕ) (C : Conf) :
    ((n.factorial : L)⁻¹) • ((K.baseChange L).classWeighted m ^ n)
        ((K.baseChange L).toClassAlgebra (Finsupp.single C 1)) =
      ∑ N ∈ K.matchings C with N.card = n,
        (K.baseChange L).markProd m C N • K.classAlgebraMap L (K.averagedValue C N) := by
  rw [(K.baseChange L).inv_factorial_smul_classWeighted_pow h1.baseChange h2.baseChange m n C]
  simp only [averagedValue_baseChange]
  rfl

/-- **Proposition 3.14**, *Matching identity* (ALG-021), for marks in a field `L` that contains `k`:
under (C1) and the standing axiom (C2), `e^{D_m} [C] = ∑_N m(N) val(C, N)` over the matchings `N`
of `C`, in `Λ(𝕂_L)`, with `D_m` the operator of the base change and `val(C, N)` the averaged value
of `𝕂`. -/
theorem locExp_classWeighted_single_baseChange (h1 : K.TypesKept) (h2 : K.Natural)
    (m : Sym2 Ty → L) (C : Conf) :
    locExp ((K.baseChange L).classWeighted m)
        ((K.baseChange L).toClassAlgebra (Finsupp.single C 1)) =
      ∑ N ∈ K.matchings C,
        (K.baseChange L).markProd m C N • K.classAlgebraMap L (K.averagedValue C N) := by
  rw [(K.baseChange L).locExp_classWeighted_single h1.baseChange h2.baseChange m C]
  simp only [averagedValue_baseChange]
  rfl

/-- **Proposition 3.14** (ALG-021) for marks in `k[τ]`, the polynomials `MvPolynomial ι k` in the
formal parameters `τ_i`, read in their field of fractions `k(τ)`: under (C1) and the standing axiom
(C2), `e^{D_m} [C] = ∑_N m(N) val(C, N)`, with `m(N) = ∏_{P ∈ N} m(P)` in `k[τ]`. -/
theorem locExp_classWeighted_single_polynomial {ι : Type*} (h1 : K.TypesKept) (h2 : K.Natural)
    (m : Sym2 Ty → MvPolynomial ι k) (C : Conf) :
    locExp ((K.baseChange (FractionRing (MvPolynomial ι k))).classWeighted
        (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) ∘ m))
        ((K.baseChange (FractionRing (MvPolynomial ι k))).toClassAlgebra (Finsupp.single C 1)) =
      ∑ N ∈ K.matchings C, algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k))
          (∏ P ∈ N, m (K.edge C P)) •
        K.classAlgebraMap (FractionRing (MvPolynomial ι k)) (K.averagedValue C N) := by
  rw [locExp_classWeighted_single_baseChange h1 h2]
  simp only [markProd, map_prod]
  rfl

end LinearContractionSystem

end Contraction
