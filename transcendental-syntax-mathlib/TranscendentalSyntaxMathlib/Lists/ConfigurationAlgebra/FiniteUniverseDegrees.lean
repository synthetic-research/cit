import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.FiniteUniverseCounts

/-!
# Counts over a finite universe: the classes in each degree

Paper II (Algebra) at main 2318641a, Proposition 6.12(3) (ALG-083), *Counts over a finite
universe*. Let `X` be a flat programme finite in each degree and `U` a finite universe for `X`
with `q` elements (`FiniteUniverse.lean`). In each degree `n`, `Int_{B,R}(X^{gr,U})` has finitely
many classes, `T_n(q)` of them, with the total weight `W_n(q)`, where
`T_n(q) := ∑_{[Γ]} Pol_{Aut Γ, Par(Γ)}(q)` and `W_n(q) := ∑_{[Γ]} w(Γ) q^{|Par(Γ)|}/|Aut Γ|`, over
the classes of `Int_{B,R}(X)` of degree `n`. These are polynomials in `q`, and their values at
`q = 1` are the number of classes of `Int_{B,R}(X)` of degree `n` and their total weight. If the
values of `X` have no constant other than `c`, then over `U = {c}` the functor
`Int_{B,R}(X^{gr,U}) ≅ ∫Sol_U → Int_{B,R}(X)` that forgets the solution is an isomorphism of
groupoids that keeps weights and degrees. This module proves Proposition 6.12(3).

**Reading.** As in `FiniteUniverseCounts.lean`, positions lie in an infinite type, `Par(Γ)` is read
with Lean's principal unifier of `E(Γ)`, flatness is read on the interactions admissible on every
symbol, and a ground solution is kept by its components. A class of `Int_{B,R}(X^{gr,U})` lies over
the class of the interaction over `X` under its objects (`forgetGround`). The sums over the classes
take the chosen object `κ.out` of each class `κ`, and `Aut Γ` acts on `Par(Γ)` through `μ`
(`parameterPerm`). `T_n` and `W_n` are polynomials over `ℚ` and over `k` that do not depend on `U`,
and the number of classes and their total weight are their values at `q = |U|`, for every finite
universe `U`. The total weight of a set of classes is the sum of the weights `w(Γ)/|Aut Γ|`, as in
the terms of the series (`ValuedGroupoid.term`), with `|Aut Γ|` the number of morphisms `Γ → Γ`. An
isomorphism of groupoids is read as a functor that is bijective on objects and on each set of
morphisms. Apart from finiteness, `W_n(1)` and the last sentence, `X` has finite hom-sets, as the
groupoids of Paper II have, so that `Aut Γ` is finite; the total weight lies in a field of
characteristic `0`, as in Paper II. The last sentence holds for every flat programme, finite in each
degree or not.

**Equality kinds.** The number of classes is an equality of rational numbers, and the total weight
an equality in `k`. The values at `q = 1` are equalities of rational numbers and of elements of `k`.
The last sentence states that the functor is bijective on objects and on each set of morphisms, with
equalities of weights and of degrees.

**Proof route.** The paper's. By Lemma 4.8(3) (`finiteInEachDegree_interactions`), `Int_{B,R}(X)`
has finitely many classes of degree `n`, and the classes of `Int_{B,R}(X^{gr,U})` of degree `n`
are, over each of them, the classes over it (`groundClassesDegreeEquiv`). By Theorem 6.7(2) with
`U` (`groundClassesEquiv`), those over the class of `Γ` are the orbits of `Aut Γ` on `Sol_U(Γ)`,
and by Proposition 6.8(1) and (4) with `U`, `σ = θν ↦ ν` carries them to the orbits on the maps
`Par(Γ) → U`, acted on by `ν ↦ ν ∘ μ_α⁻¹`. Burnside's lemma counts these as
`Pol_{Aut Γ, Par(Γ)}(q)` (`card_orbits_maps`). The class of `Γ^σ` has the weight `w(Γ)` and the
automorphism group `Stab(σ)` (`autGroundInteractionsMulEquiv`), so the orbit–stabiliser count
(`sum_inv_card_stabilizer`) gives their total weight `w(Γ) q^{|Par(Γ)|}/|Aut Γ|`. Over `U = {c}`,
each `Sol_U(Γ)` has one element, so the functor that forgets it is bijective on objects and, as
`Sol_U(h)` maps the one element to the one element, on morphisms.

* `LabelledProgramme.parametersMulAction`: the action of `Aut Γ` on `Par(Γ)` through `μ`;
  `parametersEquivOfFlat_symm_smul`: `σ = θν ↦ ν` carries the action on `Sol_U(Γ)` to
  `ν ↦ ν ∘ μ_α⁻¹`; `groundSolutionsOrbitsEquiv`: the orbits on `Sol_U(Γ)` are the orbits on the
  maps `Par(Γ) → U`; `finite_groundSolutions` and `card_groundSolutions`: `Sol_U(Γ)` has
  `q^{|Par(Γ)|}` elements.
* `degree_forgetGround` and `weight_forgetGround`: the interaction over `X` under an object of
  `Int_{B,R}(X^{gr,U})` has its degree and weight; `groundClassesDegreeEquiv`: the classes of
  degree `n`, sorted by the class of `Int_{B,R}(X)` that they lie over;
  `finite_groundClasses_over`, `groundClassesEquiv_out`, `weight_groundClassesEquiv` and
  `natCard_hom_groundClassesEquiv`: the classes over the class of `Γ`, the weight `w(Γ)` and the
  `|Stab(σ)|` automorphisms of the class of `Γ^σ`; `sum_weight_groundClasses_over`: their total
  weight `w(Γ) q^{|Par(Γ)|}/|Aut Γ|`.
* `classPolynomial` and `weightPolynomial`: **`T_n` and `W_n`**.
  `finiteInEachDegree_grounding_interactions`, `card_groundClasses_degree` and
  `sum_weight_groundClasses_degree`: **Proposition 6.12(3): `Int_{B,R}(X^{gr,U})` is finite in
  each degree, with `T_n(q)` classes of degree `n` and the total weight `W_n(q)`**;
  `classPolynomial_eval_one` and `weightPolynomial_eval_one`: **the values at `q = 1`**.
* `isFiniteUniverse_singleton`: `{c}` is a finite universe when the values of `X` have no constant
  other than `c`; `subsingleton_groundSolutions_singleton` and `groundSolutionSingleton`: then each
  `Sol_{{c}}(Γ)` has one element;
  `forgetGround_bijective_singleton`: **the last sentence of Proposition 6.12(3)**.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`LabelledProgramme.Flat`, `IsFiniteUniverse` with its fields and
`IsFiniteUniverse.subset_groundTerms`, `admissible_univ`, `parametersEquivOfFlat`,
`groundSolutions_map_parametersEquivOfFlat` and `Term.constants` (`FiniteUniverse.lean`);
`LabelledProgramme.finite_aut` and `parameterPerm` (`FiniteUniverseCounts.lean`);
`LabelledProgramme.grounding`, `groundSolutions`, `groundInteractions`, `groundInteractionsInverse`,
`forgetGround`, `groundClassesEquiv`, `groundClassesEquiv_mk` and `autGroundInteractionsMulEquiv`,
and `groundTerms` (`Grounding.lean`); `LabelledProgramme.parameters` (`HiddenParameters.lean`);
`LabelledProgramme` with `LabelledProgramme.FiniteInEachDegree` and the field
`LabelledProgramme.toGroupoidOver` (`LabelledProgrammes.lean`); `Item.arg` (`Matching.lean`);
`PlacedList.positions` and `PlacedList.item` (`PlacedConfiguration.lean`); `Label` and
`PlacedLabelledList.values` (`PlacedLabelledConfiguration.lean`);
`LabelledProgramme.InteractionGroupoid`, `interactions`, `finiteInEachDegree_interactions` and
`solvable_of_mem` (`ProgrammeExecutions.lean`); and `LabelledProgramme.list`
(`ProgrammeInteractions.lean`). From `TranscendentalSyntaxMathlib/Algebra/`: `orbitPolynomial`,
`orbitPolynomial_eval_one`, `card_orbits_maps`, `orbitsEquivOfEquivariant` and
`sum_inv_card_stabilizer` (`BurnsideCounts.lean`); `autMulAction` (`CategoriesOfElements.lean`);
`IndexedFamily.MarkedPairs.pairs` (`FamilyComponents.lean`); `IsoClasses`, `isoClass`,
`isoClass_eq_iff`, `isoClass_out`, `nonempty_hom_out` and `natCard_hom_out` (`GroupoidSeries.lean`);
and the fields `GroupoidOver.weight`, `GroupoidOver.degree`, `GroupoidOver.weight_eq_of_hom` and
`GroupoidOver.degree_eq_of_hom` (`GroupoidsOver.lean`). The core declarations used are `Term` and
`Term.symbol`. The lists give the declarations that the code writes; the module's terms also contain
others, which are not listed: instances, fields and constructors that Lean fills in, and
declarations in the statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory MulAction

universe u v u' v'

namespace LabelledProgramme

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {I : Type u'} [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I) {U : Set (Term Symbol)}

/-! ## The orbits on the ground solutions -/

section Orbits

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

/-- The action of `Aut Γ` on `Par(Γ)` through `μ` (`parameterPerm`), used as a local instance. -/
noncomputable abbrev parametersMulAction (Γ : X.InteractionGroupoid B R) :
    MulAction (Aut Γ) (X.parameters Γ.obj Γ.val.1.pairs) :=
  MulAction.compHom _ (X.parameterPerm Γ)

attribute [local instance] autMulAction arrowAction parametersMulAction

/-- **`σ = θν ↦ ν` carries the action of `α` on `Sol_U(Γ)` to `ν ↦ ν ∘ μ_α⁻¹`** (Proposition
6.8(4) with `U`): `Sol_U(α)(θν) = θ(ν ∘ μ_α⁻¹)` (`groundSolutions_map_parametersEquivOfFlat`). -/
theorem parametersEquivOfFlat_symm_smul (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) (α : Aut Γ) (σ : (X.groundSolutions U B R).obj Γ) :
    (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ)).symm
        (α • σ) =
      α • (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ)
        (X.solvable_of_mem Γ)).symm σ := by
  let pe := parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ)
  obtain ⟨ν, hν⟩ := pe.surjective σ
  have e₁ : pe.symm (α • σ) = ν ∘ (X.parameterPerm Γ α).symm := by
    have := congrArg pe.symm (groundSolutions_map_parametersEquivOfFlat hX hU α.asIso.hom ν)
    rw [Equiv.symm_apply_apply, hν] at this
    exact this
  have e₂ : pe.symm σ = ν := by
    rw [← hν, Equiv.symm_apply_apply]
  have hinv : (X.parameterPerm Γ α).symm = X.parameterPerm Γ α⁻¹ := by
    rw [map_inv, Equiv.Perm.inv_def]
  refine e₁.trans ?_
  rw [e₂, hinv]
  rfl

/-- **The orbits of `Aut Γ` on `Sol_U(Γ)` are its orbits on the maps `Par(Γ) → U`**, acted on by
`ν ↦ ν ∘ μ_α⁻¹`: the bijection `σ = θν ↦ ν` of Proposition 6.8(1) with `U` is equivariant
(`parametersEquivOfFlat_symm_smul`). -/
noncomputable def groundSolutionsOrbitsEquiv (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) :
    orbitRel.Quotient (Aut Γ) ((X.groundSolutions U B R).obj Γ) ≃
      orbitRel.Quotient (Aut Γ) (X.parameters Γ.obj Γ.val.1.pairs → U) :=
  orbitsEquivOfEquivariant
    (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ)).symm
    (X.parametersEquivOfFlat_symm_smul hX hU Γ)

/-- `Sol_U(Γ)` is finite: it is in bijection with the maps `Par(Γ) → U` (Proposition 6.8(1) with
`U`). -/
theorem finite_groundSolutions (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) : Finite ((X.groundSolutions U B R).obj Γ) := by
  have := hU.finite.to_subtype
  exact Finite.of_equiv _
    (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ))

/-- `Sol_U(Γ)` has `q^{|Par(Γ)|}` elements. -/
theorem card_groundSolutions (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) :
    Nat.card ((X.groundSolutions U B R).obj Γ) =
      Nat.card U ^ (X.parameters Γ.obj Γ.val.1.pairs).card :=
  (Nat.card_congr (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ)
    (X.solvable_of_mem Γ)).symm).trans (Nat.card_fun.trans (by rw [Nat.card_eq_finsetCard]))

end Orbits

/-! ## The classes over the classes of `Int_{B,R}(X)` -/

section Over

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

/-- The interaction over `X` under an object of `Int_{B,R}(X^{gr,U})` has its degree. -/
theorem degree_forgetGround (hU : U ⊆ groundTerms Symbol)
    (b : (X.grounding U).InteractionGroupoid B R) :
    (X.interactions B R).toGroupoidOver.degree ((X.forgetGround U B R hU).obj b) =
      ((X.grounding U).interactions B R).toGroupoidOver.degree b :=
  rfl

/-- The interaction over `X` under an object of `Int_{B,R}(X^{gr,U})` has its weight. -/
theorem weight_forgetGround (hU : U ⊆ groundTerms Symbol)
    (b : (X.grounding U).InteractionGroupoid B R) :
    (X.interactions B R).toGroupoidOver.weight ((X.forgetGround U B R hU).obj b) =
      ((X.grounding U).interactions B R).toGroupoidOver.weight b :=
  rfl

variable (U) in
/-- **The classes of `Int_{B,R}(X^{gr,U})` of degree `n`, sorted by the class of `Int_{B,R}(X)`
that they lie over**: a class `c` goes to the class of the interaction over `X` under `c.out`
(`forgetGround`), which has the degree `n` (`degree_forgetGround`), and to `c` itself. -/
noncomputable def groundClassesDegreeEquiv (hU : U ⊆ groundTerms Symbol) (n : ℕ) :
    {c : IsoClasses ((X.grounding U).InteractionGroupoid B R) //
        ((X.grounding U).interactions B R).toGroupoidOver.degree c.out = n} ≃
      Σ κ : {κ : IsoClasses (X.InteractionGroupoid B R) //
          (X.interactions B R).toGroupoidOver.degree κ.out = n},
        {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
          ∃ b, Quotient.mk _ b = c ∧ IsIsomorphic ((X.forgetGround U B R hU).obj b) κ.1.out} where
  toFun c := ⟨⟨isoClass ((X.forgetGround U B R hU).obj c.1.out),
      ((X.interactions B R).toGroupoidOver.degree_eq_of_hom
        (nonempty_hom_out ((X.forgetGround U B R hU).obj c.1.out)).some).symm.trans
        ((X.degree_forgetGround hU c.1.out).trans c.2)⟩,
    ⟨c.1, c.1.out, Quotient.out_eq _, (isIsomorphicSetoid _).iseqv.symm (Quotient.mk_out' _)⟩⟩
  invFun p := ⟨p.2.1, by
    obtain ⟨b, hb, ⟨e⟩⟩ := p.2.2
    obtain ⟨e₁⟩ : IsIsomorphic p.2.1.out b :=
      Quotient.exact ((Quotient.out_eq p.2.1).trans hb.symm)
    exact ((((X.grounding U).interactions B R).toGroupoidOver.degree_eq_of_hom e₁.hom).symm.trans
      (X.degree_forgetGround hU b).symm).trans
      (((X.interactions B R).toGroupoidOver.degree_eq_of_hom e.hom).symm.trans p.1.2)⟩
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨b, hb, ⟨e⟩⟩ := p.2.2
    obtain ⟨e₁⟩ : IsIsomorphic p.2.1.out b :=
      Quotient.exact ((Quotient.out_eq p.2.1).trans hb.symm)
    refine Sigma.subtype_ext (Subtype.ext ?_) rfl
    exact (isoClass_eq_iff.2 ⟨(X.forgetGround U B R hU).map e₁.hom ≫ e.hom⟩).trans
      (isoClass_out p.1.1)

/-- The classes over the class of `Γ` are finitely many: they are the orbits on the finite set
`Sol_U(Γ)` (`groundClassesEquiv`). -/
theorem finite_groundClasses_over (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (Γ : X.InteractionGroupoid B R) :
    Finite {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
      ∃ b, Quotient.mk _ b = c ∧
        IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) Γ} := by
  have := X.finite_groundSolutions hX hU Γ
  exact Finite.of_equiv _ (X.groundClassesEquiv U hU.subset_groundTerms Γ)

attribute [local instance] autMulAction

/-- The class over the class of `Γ` of an orbit `ω` of `Aut Γ` on `Sol_U(Γ)` is the class of
`Γ^σ`, for the chosen element `σ = ω.out` of `ω` (`groundClassesEquiv_mk`). -/
theorem groundClassesEquiv_out (hU : U ⊆ groundTerms Symbol) (Γ : X.InteractionGroupoid B R)
    (ω : orbitRel.Quotient (Aut Γ) ((X.groundSolutions U B R).obj Γ)) :
    (X.groundClassesEquiv U hU Γ ω).1 =
      isoClass ((X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ ω.out)) :=
  (congrArg (fun ω' => (X.groundClassesEquiv U hU Γ ω').1) (Quotient.out_eq ω).symm).trans
    (X.groundClassesEquiv_mk U hU Γ ω.out)

/-- The class of `Γ^σ` has the weight `w(Γ)` (Theorem 6.7(1) with `U`). -/
theorem weight_groundClassesEquiv (hU : U ⊆ groundTerms Symbol) (Γ : X.InteractionGroupoid B R)
    (ω : orbitRel.Quotient (Aut Γ) ((X.groundSolutions U B R).obj Γ)) :
    ((X.grounding U).interactions B R).toGroupoidOver.weight
        (X.groundClassesEquiv U hU Γ ω).1.out =
      (X.interactions B R).toGroupoidOver.weight Γ := by
  rw [X.groundClassesEquiv_out hU Γ ω]
  exact (((X.grounding U).interactions B R).toGroupoidOver.weight_eq_of_hom
    (nonempty_hom_out _).some).symm

/-- The class of `Γ^σ` has `|Stab(σ)|` automorphisms (Theorem 6.7(2) with `U`,
`autGroundInteractionsMulEquiv`). -/
theorem natCard_hom_groundClassesEquiv (hU : U ⊆ groundTerms Symbol)
    (Γ : X.InteractionGroupoid B R)
    (ω : orbitRel.Quotient (Aut Γ) ((X.groundSolutions U B R).obj Γ)) :
    Nat.card ((X.groundClassesEquiv U hU Γ ω).1.out ⟶ (X.groundClassesEquiv U hU Γ ω).1.out) =
      Nat.card (stabilizer (Aut Γ) ω.out) := by
  rw [X.groundClassesEquiv_out hU Γ ω, natCard_hom_out]
  exact (Nat.card_congr (Aut.isoEquiv.trans (Groupoid.isoEquivHom _ _))).symm.trans
    (Nat.card_congr (X.autGroundInteractionsMulEquiv U Γ ω.out).toEquiv)

/-- **The total weight of the classes over the class of `Γ`** (the proof of Proposition 6.12(3)):
`w(Γ) q^{|Par(Γ)|}/|Aut Γ|`. The class of `Γ^σ` has the weight `w(Γ)` and `|Stab(σ)|`
automorphisms, and the sum of `1/|Stab(σ)|` over the orbits is `|Sol_U(Γ)|/|Aut Γ|`
(`sum_inv_card_stabilizer`). -/
theorem sum_weight_groundClasses_over [CharZero k] [∀ x x' : I, Finite (x ⟶ x')] (hX : X.Flat)
    (hU : X.IsFiniteUniverse U) (Γ : X.InteractionGroupoid B R) :
    ∑ᶠ c : {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧
          IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) Γ},
      ((X.grounding U).interactions B R).toGroupoidOver.weight c.1.out /
        Nat.card (c.1.out ⟶ c.1.out) =
      (X.interactions B R).toGroupoidOver.weight Γ / Nat.card (Γ ⟶ Γ) *
        (Nat.card U : k) ^ (X.parameters Γ.obj Γ.val.1.pairs).card := by
  classical
  have := X.finite_aut Γ
  have := X.finite_groundSolutions hX hU Γ
  have := Fintype.ofFinite (orbitRel.Quotient (Aut Γ) ((X.groundSolutions U B R).obj Γ))
  have hs := sum_inv_card_stabilizer (G := Aut Γ) (X := (X.groundSolutions U B R).obj Γ)
  rw [finsum_eq_sum_of_fintype] at hs
  have hk := congrArg (Rat.cast : ℚ → k) hs
  push_cast at hk
  rw [← finsum_comp_equiv (X.groundClassesEquiv U hU.subset_groundTerms Γ),
    finsum_eq_sum_of_fintype]
  simp only [weight_groundClassesEquiv, natCard_hom_groundClassesEquiv]
  simp only [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  simp only [← div_eq_mul_inv] at hk ⊢
  have hAut : Nat.card (Aut Γ) = Nat.card (Γ ⟶ Γ) :=
    Nat.card_congr (Aut.isoEquiv.trans (Groupoid.isoEquivHom Γ Γ))
  rw [hk, X.card_groundSolutions hX hU Γ, Nat.cast_pow, hAut]
  ring

end Over

/-! ## Proposition 6.12(3) -/

section Degrees

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

attribute [local instance] parametersMulAction

variable (B R) in
/-- **`T_n`** (Proposition 6.12(3)): the polynomial `∑_{[Γ]} Pol_{Aut Γ, Par(Γ)}`, over the classes
`[Γ]` of `Int_{B,R}(X)` of degree `n`, with the chosen object `κ.out` of each class `κ` and `Aut Γ`
acting on `Par(Γ)` through `μ` (`parametersMulAction`). -/
noncomputable def classPolynomial (n : ℕ) : Polynomial ℚ :=
  ∑ᶠ κ : {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n},
    orbitPolynomial (Aut κ.1.out) (X.parameters κ.1.out.obj κ.1.out.val.1.pairs)

variable (B R) in
/-- **`W_n`** (Proposition 6.12(3)): the polynomial `∑_{[Γ]} w(Γ)/|Aut Γ| X^{|Par(Γ)|}`, over the
classes `[Γ]` of `Int_{B,R}(X)` of degree `n`, with the chosen object `κ.out` of each class `κ` and
`|Aut Γ|` the number of morphisms `Γ → Γ`. -/
noncomputable def weightPolynomial (n : ℕ) : Polynomial k :=
  ∑ᶠ κ : {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n},
    Polynomial.C ((X.interactions B R).toGroupoidOver.weight κ.1.out /
        Nat.card (κ.1.out ⟶ κ.1.out)) *
      Polynomial.X ^ (X.parameters κ.1.out.obj κ.1.out.val.1.pairs).card

/-- **Proposition 6.12(3), finiteness**: for a flat programme `X` finite in each degree and a
finite universe `U`, `Int_{B,R}(X^{gr,U})` is finite in each degree: its classes of degree `n` lie
over the finitely many classes of `Int_{B,R}(X)` of degree `n` (Lemma 4.8(3),
`finiteInEachDegree_interactions`), with finitely many over each (`finite_groundClasses_over`). -/
theorem finiteInEachDegree_grounding_interactions (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (hXf : X.FiniteInEachDegree) : ((X.grounding U).interactions B R).FiniteInEachDegree := by
  intro n
  have : Finite {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n} :=
    (X.finiteInEachDegree_interactions B R hXf n).to_subtype
  have : ∀ κ : {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n},
      Finite {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧
          IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) κ.1.out} :=
    fun κ => X.finite_groundClasses_over hX hU κ.1.out
  exact Set.finite_coe_iff.1
    (Finite.of_equiv _ (X.groundClassesDegreeEquiv U hU.subset_groundTerms n).symm)

/-- **Proposition 6.12(3), the count**: for a flat programme `X` with finite hom-sets, finite in
each degree, and a finite universe `U` with `q` elements, `Int_{B,R}(X^{gr,U})` has `T_n(q)`
classes of degree `n`: over the class of `Γ`, the orbits of `Aut Γ` on the maps `Par(Γ) → U`
(`groundClassesEquiv`, `groundSolutionsOrbitsEquiv`), which Burnside's lemma counts as
`Pol_{Aut Γ, Par(Γ)}(q)` (`card_orbits_maps`). -/
theorem card_groundClasses_degree [∀ x x' : I, Finite (x ⟶ x')] (hX : X.Flat)
    (hU : X.IsFiniteUniverse U) (hXf : X.FiniteInEachDegree) (n : ℕ) :
    (Nat.card {c : IsoClasses ((X.grounding U).InteractionGroupoid B R) //
        ((X.grounding U).interactions B R).toGroupoidOver.degree c.out = n} : ℚ) =
      (X.classPolynomial B R n).eval (Nat.card U : ℚ) := by
  have : Finite {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n} :=
    (X.finiteInEachDegree_interactions B R hXf n).to_subtype
  have := Fintype.ofFinite {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n}
  have : ∀ κ : {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n},
      Finite {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧
          IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) κ.1.out} :=
    fun κ => X.finite_groundClasses_over hX hU κ.1.out
  have := hU.finite.to_subtype
  rw [Nat.card_congr (X.groundClassesDegreeEquiv U hU.subset_groundTerms n), Nat.card_sigma,
    Nat.cast_sum, classPolynomial, finsum_eq_sum_of_fintype, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have := X.finite_aut κ.1.out
  rw [← Nat.card_congr (X.groundClassesEquiv U hU.subset_groundTerms κ.1.out),
    Nat.card_congr (X.groundSolutionsOrbitsEquiv hX hU κ.1.out)]
  exact card_orbits_maps U

/-- **Proposition 6.12(3), the total weight**: for `X` and `U` as in `card_groundClasses_degree`
and weights in a field of characteristic `0`, the classes of `Int_{B,R}(X^{gr,U})` of degree `n`
have the total weight `W_n(q)`: over the class of `Γ`, `w(Γ) q^{|Par(Γ)|}/|Aut Γ|`
(`sum_weight_groundClasses_over`). -/
theorem sum_weight_groundClasses_degree [CharZero k] [∀ x x' : I, Finite (x ⟶ x')]
    (hX : X.Flat) (hU : X.IsFiniteUniverse U) (hXf : X.FiniteInEachDegree) (n : ℕ) :
    ∑ᶠ c : {c : IsoClasses ((X.grounding U).InteractionGroupoid B R) //
        ((X.grounding U).interactions B R).toGroupoidOver.degree c.out = n},
      ((X.grounding U).interactions B R).toGroupoidOver.weight c.1.out /
        Nat.card (c.1.out ⟶ c.1.out) =
      (X.weightPolynomial B R n).eval (Nat.card U : k) := by
  classical
  have : Finite {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n} :=
    (X.finiteInEachDegree_interactions B R hXf n).to_subtype
  have := Fintype.ofFinite {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n}
  have : ∀ κ : {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n},
      Fintype {c : Quotient (isIsomorphicSetoid ((X.grounding U).InteractionGroupoid B R)) //
        ∃ b, Quotient.mk _ b = c ∧
          IsIsomorphic ((X.forgetGround U B R hU.subset_groundTerms).obj b) κ.1.out} :=
    fun κ => have := X.finite_groundClasses_over hX hU κ.1.out; Fintype.ofFinite _
  rw [← finsum_comp_equiv (X.groundClassesDegreeEquiv U hU.subset_groundTerms n).symm,
    finsum_eq_sum_of_fintype, Fintype.sum_sigma, weightPolynomial, finsum_eq_sum_of_fintype,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← X.sum_weight_groundClasses_over hX hU κ.1.out, finsum_eq_sum_of_fintype]
  rfl

/-- **Proposition 6.12(3), the value of `T_n` at `q = 1`**: the number of classes of
`Int_{B,R}(X)` of degree `n`, since `Pol_{G,Y}(1) = 1` (`orbitPolynomial_eval_one`). -/
theorem classPolynomial_eval_one [∀ x x' : I, Finite (x ⟶ x')] (hXf : X.FiniteInEachDegree)
    (n : ℕ) :
    (X.classPolynomial B R n).eval 1 =
      Nat.card {κ : IsoClasses (X.InteractionGroupoid B R) //
        (X.interactions B R).toGroupoidOver.degree κ.out = n} := by
  have : Finite {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n} :=
    (X.finiteInEachDegree_interactions B R hXf n).to_subtype
  have := Fintype.ofFinite {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n}
  rw [classPolynomial, finsum_eq_sum_of_fintype, Polynomial.eval_finsetSum,
    Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum,
    Nat.cast_one]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have := X.finite_aut κ.1.out
  exact orbitPolynomial_eval_one

/-- **Proposition 6.12(3), the value of `W_n` at `q = 1`**: the total weight of the classes of
`Int_{B,R}(X)` of degree `n`. -/
theorem weightPolynomial_eval_one (hXf : X.FiniteInEachDegree) (n : ℕ) :
    (X.weightPolynomial B R n).eval 1 =
      ∑ᶠ κ : {κ : IsoClasses (X.InteractionGroupoid B R) //
          (X.interactions B R).toGroupoidOver.degree κ.out = n},
        (X.interactions B R).toGroupoidOver.weight κ.1.out / Nat.card (κ.1.out ⟶ κ.1.out) := by
  have : Finite {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n} :=
    (X.finiteInEachDegree_interactions B R hXf n).to_subtype
  have := Fintype.ofFinite {κ : IsoClasses (X.InteractionGroupoid B R) //
      (X.interactions B R).toGroupoidOver.degree κ.out = n}
  rw [weightPolynomial, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]

end Degrees

/-! ## A universe with one constant -/

section Singleton

/-- **`{c}` is a finite universe** for `X` when the values of `X` have no constant other than
`c`. -/
theorem isFiniteUniverse_singleton {c : Symbol}
    (hc : ∀ (x : I), ∀ r ∈ (X.list x).values.positions,
      ∀ a ∈ Term.constants (Item.arg ((X.list x).values.item r)), a = c) :
    X.IsFiniteUniverse {Term.symbol c} where
  finite := Set.finite_singleton _
  nonempty := Set.singleton_nonempty _
  constant _ ht := ⟨c, Set.mem_singleton_iff.1 ht⟩
  symbol_mem x r hr a ha := Set.mem_singleton_iff.2 (congrArg Term.symbol (hc x r hr a ha))

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}

/-- Over `U = {c}`, `Sol_U(Γ)` has at most one element: it is in bijection with the maps
`Par(Γ) → {c}` (Proposition 6.8(1) with `U`). -/
theorem subsingleton_groundSolutions_singleton (hX : X.Flat) {c : Symbol}
    (hc : ∀ (x : I), ∀ r ∈ (X.list x).values.positions,
      ∀ a ∈ Term.constants (Item.arg ((X.list x).values.item r)), a = c)
    (Γ : X.InteractionGroupoid B R) :
    Subsingleton ((X.groundSolutions {Term.symbol c} B R).obj Γ) :=
  (parametersEquivOfFlat hX (X.isFiniteUniverse_singleton hc) Γ.val.2.1 (admissible_univ Γ)
    (X.solvable_of_mem Γ)).symm.subsingleton

variable (B R) in
/-- Over `U = {c}`, the ground solution `θν ∈ Sol_U(Γ)` of the map `ν : Par(Γ) → {c}`, the one
element of `Sol_U(Γ)` (`subsingleton_groundSolutions_singleton`). -/
noncomputable def groundSolutionSingleton (hX : X.Flat) {c : Symbol}
    (hc : ∀ (x : I), ∀ r ∈ (X.list x).values.positions,
      ∀ a ∈ Term.constants (Item.arg ((X.list x).values.item r)), a = c)
    (Γ : X.InteractionGroupoid B R) : (X.groundSolutions {Term.symbol c} B R).obj Γ :=
  parametersEquivOfFlat hX (X.isFiniteUniverse_singleton hc) Γ.val.2.1 (admissible_univ Γ)
    (X.solvable_of_mem Γ) fun _ => ⟨Term.symbol c, Set.mem_singleton _⟩

/-- **Proposition 6.12(3), its last sentence**: if the values of a flat programme `X` have no
constant other than `c`, then over `U = {c}` the functor `Int_{B,R}(X^{gr,U}) ≅ ∫Sol_U →
Int_{B,R}(X)` that forgets the solution (`forgetGround`) is bijective on objects and on each set
of morphisms, an isomorphism of groupoids, and it keeps weights and degrees. Each `Sol_U(Γ)` has
one element (`subsingleton_groundSolutions_singleton`, `groundSolutionSingleton`), so an object
`(Γ, σ)` of `∫Sol_U` is determined by `Γ`, and a morphism `Γ → Γ'` carries the one element of
`Sol_U(Γ)` to the one element of `Sol_U(Γ')`. -/
theorem forgetGround_bijective_singleton (hX : X.Flat) {c : Symbol}
    (hc : ∀ (x : I), ∀ r ∈ (X.list x).values.positions,
      ∀ a ∈ Term.constants (Item.arg ((X.list x).values.item r)), a = c) :
    Function.Bijective (X.forgetGround {Term.symbol c} B R
        (X.isFiniteUniverse_singleton hc).subset_groundTerms).obj ∧
      (∀ b b' : (X.grounding {Term.symbol c}).InteractionGroupoid B R,
        Function.Bijective fun f : b ⟶ b' => (X.forgetGround {Term.symbol c} B R
          (X.isFiniteUniverse_singleton hc).subset_groundTerms).map f) ∧
      (∀ b, (X.interactions B R).toGroupoidOver.weight ((X.forgetGround {Term.symbol c} B R
          (X.isFiniteUniverse_singleton hc).subset_groundTerms).obj b) =
        ((X.grounding {Term.symbol c}).interactions B R).toGroupoidOver.weight b) ∧
      ∀ b, (X.interactions B R).toGroupoidOver.degree ((X.forgetGround {Term.symbol c} B R
          (X.isFiniteUniverse_singleton hc).subset_groundTerms).obj b) =
        ((X.grounding {Term.symbol c}).interactions B R).toGroupoidOver.degree b := by
  have hU := (X.isFiniteUniverse_singleton hc).subset_groundTerms
  have hS : ∀ Γ : X.InteractionGroupoid B R,
      Subsingleton ((X.groundSolutions {Term.symbol c} B R).obj Γ) :=
    X.subsingleton_groundSolutions_singleton hX hc
  refine ⟨⟨fun b b' h => ?_, fun Γ => ⟨(X.groundInteractions _ B R).obj
      ((X.groundSolutions _ B R).elementsMk Γ (X.groundSolutionSingleton B R hX hc Γ)), rfl⟩⟩,
    fun b b' => ⟨fun f f' h => ?_, fun g => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have h₁ : (X.groundInteractionsInverse _ B R hU).obj b =
        (X.groundInteractionsInverse _ B R hU).obj b' :=
      Functor.Elements.ext _ _ h (Subsingleton.elim _ _)
    exact congrArg (X.groundInteractions _ B R).obj h₁
  · have h₁ : (X.groundInteractionsInverse _ B R hU).map f =
        (X.groundInteractionsInverse _ B R hU).map f' :=
      Functor.Elements.hom_ext h
    exact congrArg (X.groundInteractions _ B R).map h₁
  · exact ⟨(X.groundInteractions _ B R).map (Functor.Elements.homMk g (Subsingleton.elim _ _)),
      rfl⟩

end Singleton

end LabelledProgramme

end Contraction
