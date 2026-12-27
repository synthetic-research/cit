import TranscendentalSyntaxMathlib.Algebra.FamilySeries

/-!
# Series with values in an algebra, and sums over categories of elements

Paper II (Algebra) at main 0e8f3800, the proof of Theorem 3.15 (ALG-022), *Contraction
correspondence*, its steps *Copies* and *Orbits*, in an abstract form.

* `ValuedGroupoid.algebraSeries`: for a valued groupoid with values in a commutative `k`-algebra
  `A`, the series `∑_{[y]} w(y)/|Aut y| z^{n(y)} v(y)` in `A[[z]]`, the values added in `A`, where
  `ValuedGroupoid.series` keeps them apart in the monoid algebra `k[A]`. `algebraSeries_eq_map`:
  for a groupoid finite in each degree it is `series` read in `A` through `k[A] → A`;
  `constantCoeff_algebraSeries`: with degrees at least `1` it has no constant term;
  `seriesExp_algebraSeries`: so `e^{μ(X)} = μ(Fam(X))` holds in `A` too;
  `algebraSeries_eq_of_fullyFaithful`: a fully faithful, essentially surjective functor that keeps
  weights, degrees and values keeps it; `map_algebraSeries_of_fullyFaithful`: one that keeps
  degrees, with an injective ring homomorphism of the algebras that carries the term of each object
  to that of its image, carries it to the series of the target.
* `sum_classesOver`, `finsum_elements`, `FiniteInEachDegree.elements`,
  `coeff_algebraSeries_elements`: the fibred sum over a category of elements `∫S` of a functor `S`
  to finite sets. Summing `φ(e)/|Aut e|` over the classes of `∫S` over a class `[y]` is summing
  `(1/|Aut y|) ∑_{s ∈ S(y)} φ(y, s)`. This is the orbit count of the proof of Theorem 3.15: the
  classes of the elements `(F, N)` over `F` are the orbits of `Aut F` on `S(F)`, with stabiliser
  `Aut(F, N)`. It comes from `natCard_iso_mul_natCard_aut`, with no group action.

The package declarations used are `IsoClasses`, `isoClass`, `isoClass_eq_iff`, `isoClass_out`,
`nonempty_hom_out`, `natCard_hom_out`, `natCard_iso_mul_natCard_aut`, and `ValuedGroupoid` with
`weight_out`, `value_out`, `degree_out`, `term`, `series`, `coeff_series`, `FiniteInEachDegree`,
`Keeps`, `classMap`, `classMap_bijective`, `degree_classMap` and `natCard_hom_self_map`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`), `ValuedGroupoid.families`,
`ValuedGroupoid.FiniteInEachDegree.families` and `ValuedGroupoid.seriesExp_series`
(`TranscendentalSyntaxMathlib/Algebra/FamilySeries.lean`), and `seriesExp` and `map_seriesExp`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u' v'

namespace ValuedGroupoid

variable {k A : Type*} {Y : Type u} [Groupoid.{v} Y]

section AlgebraSeries

variable [Field k] [CommRing A] [Algebra k A] (X : ValuedGroupoid k A Y)

/-- The term of an object read in the algebra: `w(y)/|Aut y| v(y)`. -/
noncomputable def algebraTerm (y : Y) : A := (X.weight y / Nat.card (y ⟶ y)) • X.value y

theorem algebraTerm_out (y : Y) : X.algebraTerm (isoClass y).out = X.algebraTerm y := by
  rw [algebraTerm, algebraTerm, X.value_out, X.weight_out, natCard_hom_out]

/-- **The series with values in an algebra** `∑_{[y]} w(y)/|Aut y| z^{n(y)} v(y)`, the values
added in `A`: in degree `d`, the sum of the terms of the classes of degree `d`, a `finsum`, which is
the paper's sum when the groupoid is finite in each degree. -/
noncomputable def algebraSeries : PowerSeries A :=
  PowerSeries.mk fun d => ∑ᶠ (κ : IsoClasses Y) (_ : κ ∈ {κ : IsoClasses Y | X.degree κ.out = d}),
    X.algebraTerm κ.out

theorem coeff_algebraSeries (d : ℕ) :
    PowerSeries.coeff d X.algebraSeries =
      ∑ᶠ (κ : IsoClasses Y) (_ : κ ∈ {κ : IsoClasses Y | X.degree κ.out = d}),
        X.algebraTerm κ.out :=
  PowerSeries.coeff_mk _ _

variable (k A) in
/-- The monoid algebra `k[A]` of the multiplicative monoid of `A` read in `A`:
`single a c ↦ c a`. -/
noncomputable abbrev evalHom : MonoidAlgebra k A →ₐ[k] A :=
  MonoidAlgebra.lift k A A (MonoidHom.id A)

theorem evalHom_term (y : Y) : evalHom k A (X.term y) = X.algebraTerm y := by
  rw [term, MonoidAlgebra.lift_single]
  rfl

/-- For a groupoid finite in each degree, the series with values in `A` is the series in `k[A]`
read in `A`. -/
theorem algebraSeries_eq_map (hX : X.FiniteInEachDegree) :
    X.algebraSeries = PowerSeries.map (evalHom k A).toRingHom X.series := by
  ext d
  rw [coeff_algebraSeries, PowerSeries.coeff_map, coeff_series,
    finsum_mem_eq_finite_toFinset_sum _ (hX d), finsum_mem_eq_finite_toFinset_sum _ (hX d),
    map_sum]
  exact Finset.sum_congr rfl fun κ _ => (X.evalHom_term κ.out).symm

omit [Algebra k A] in
/-- With degrees at least `1`, the series has no constant term. -/
theorem constantCoeff_series (hn : ∀ y, 1 ≤ X.degree y) :
    PowerSeries.constantCoeff X.series = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_series]
  have h : {κ : IsoClasses Y | X.degree κ.out = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun κ hκ => by
      have := hn κ.out
      rw [Set.mem_ofPred_eq] at hκ
      omega
  rw [h]
  exact finsum_mem_empty

/-- With degrees at least `1`, the series with values in an algebra has no constant term. -/
theorem constantCoeff_algebraSeries (hn : ∀ y, 1 ≤ X.degree y) :
    PowerSeries.constantCoeff X.algebraSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_algebraSeries]
  have h : {κ : IsoClasses Y | X.degree κ.out = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun κ hκ => by
      have := hn κ.out
      rw [Set.mem_ofPred_eq] at hκ
      omega
  rw [h]
  exact finsum_mem_empty

/-- **Copies with values in an algebra** (Lemma 4.8(1), abstract form, read in `A`): for `X` with
finite hom-sets and degrees at least `1`, finite in each degree, over a field of characteristic
`0`, `e^{μ(X)} = μ(Fam(X))` in `A[[z]]`. -/
theorem seriesExp_algebraSeries [CharZero k] [Algebra ℚ A] [∀ y y' : Y, Finite (y ⟶ y')]
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    seriesExp X.algebraSeries = X.families.algebraSeries := by
  rw [X.algebraSeries_eq_map hX,
    X.families.algebraSeries_eq_map (FiniteInEachDegree.families X hn hX),
    ← map_seriesExp _ (X.constantCoeff_series hn), X.seriesExp_series hn hX]

/-- A fully faithful, essentially surjective functor that keeps weights, degrees and values keeps
the series with values in an algebra. -/
theorem algebraSeries_eq_of_fullyFaithful {Y' : Type u'} [Groupoid.{v'} Y']
    {X' : ValuedGroupoid k A Y'} {G : Y ⥤ Y'} (h : Keeps X X' G) (hG : G.FullyFaithful)
    [G.EssSurj] : X'.algebraSeries = X.algebraSeries := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_algebraSeries, coeff_algebraSeries]
  have hdeg := degree_classMap (X := X) (X' := X') (G := G) h.degree
  refine (finsum_mem_eq_of_bijOn (s := {κ : IsoClasses Y | X.degree κ.out = d})
    (t := {κ' : IsoClasses Y' | X'.degree κ'.out = d}) (f := fun κ => X.algebraTerm κ.out)
    (g := fun κ' => X'.algebraTerm κ'.out) (classMap G) ⟨fun κ hκ => ?_, fun κ _ κ' _ h' =>
      (classMap_bijective hG).1 h', fun κ' hκ' => ?_⟩ fun κ _ => ?_).symm
  · rw [Set.mem_ofPred_eq, hdeg]
    exact hκ
  · obtain ⟨κ, rfl⟩ := (classMap_bijective hG).2 κ'
    refine ⟨κ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← hdeg]
    exact hκ'
  · rw [classMap, X'.algebraTerm_out, algebraTerm, algebraTerm, h.value, h.weight,
      natCard_hom_self_map hG]

/-- A fully faithful, essentially surjective functor that keeps degrees, with an injective ring
homomorphism of the algebras that carries the term of each object to that of its image, carries
the series with values in an algebra to that of the target. -/
theorem map_algebraSeries_of_fullyFaithful {k' A' : Type*} [Field k'] [CommRing A'] [Algebra k' A']
    {Y' : Type u'} [Groupoid.{v'} Y'] (X' : ValuedGroupoid k' A' Y') (φ : A →+* A')
    (hφ : Function.Injective φ) {G : Y ⥤ Y'} (hG : G.FullyFaithful) [G.EssSurj]
    (hdeg : ∀ y, X'.degree (G.obj y) = X.degree y)
    (hterm : ∀ y, φ (X.algebraTerm y) = X'.algebraTerm (G.obj y)) :
    PowerSeries.map φ X.algebraSeries = X'.algebraSeries := by
  have hsum : ∀ g : IsoClasses Y → A, φ (∑ᶠ κ, g κ) = ∑ᶠ κ, φ (g κ) := fun g =>
    φ.toAddMonoidHom.map_finsum_of_injective hφ g
  have hsum' : ∀ (p : Prop) (a : p → A), φ (∑ᶠ h, a h) = ∑ᶠ h, φ (a h) := fun _ a =>
    φ.toAddMonoidHom.map_finsum_of_injective hφ a
  have hcl : ∀ κ : IsoClasses Y, X'.degree (classMap G κ).out = X.degree κ.out := fun κ => by
    rw [classMap, X'.degree_out, hdeg]
  refine PowerSeries.ext fun d => ?_
  rw [PowerSeries.coeff_map, coeff_algebraSeries, coeff_algebraSeries, hsum]
  simp only [hsum']
  refine finsum_mem_eq_of_bijOn (s := {κ : IsoClasses Y | X.degree κ.out = d})
    (t := {κ' : IsoClasses Y' | X'.degree κ'.out = d}) (classMap G) ⟨fun κ hκ => ?_,
      fun κ _ κ' _ h' => (classMap_bijective hG).1 h', fun κ' hκ' => ?_⟩ fun κ _ => ?_
  · rw [Set.mem_ofPred_eq, hcl]
    exact hκ
  · obtain ⟨κ, rfl⟩ := (classMap_bijective hG).2 κ'
    refine ⟨κ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← hcl]
    exact hκ'
  · rw [classMap, X'.algebraTerm_out, hterm]

end AlgebraSeries

end ValuedGroupoid

/-! ## Sums over categories of elements -/

section Elements

variable {k : Type*} [Field k] {Y : Type u} [Groupoid.{v} Y] (S : Y ⥤ Type w)
  [∀ y, Fintype (S.obj y)]

open Classical in
/-- The classes of the elements over the class `κ`: those of the elements `(y, s)`, with `y` the
chosen object of `κ`. -/
noncomputable def classesOver (κ : IsoClasses Y) : Finset (IsoClasses S.Elements) :=
  Finset.univ.image fun s : S.obj κ.out => isoClass (S.elementsMk κ.out s)

theorem mem_classesOver {κ : IsoClasses Y} {ε : IsoClasses S.Elements} :
    ε ∈ classesOver S κ ↔ isoClass ε.out.obj = κ := by
  classical
  constructor
  · intro h
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨f⟩ := nonempty_hom_out (S.elementsMk κ.out s)
    exact (isoClass_eq_iff.2 ⟨f.hom⟩).trans (isoClass_out κ)
  · intro h
    obtain ⟨g⟩ := isoClass_eq_iff.1 (h.trans (isoClass_out κ).symm)
    refine Finset.mem_image.2 ⟨S.map g ε.out.val, Finset.mem_univ _, ?_⟩
    exact (isoClass_eq_iff.2 ⟨Functor.Elements.homMk g rfl⟩).symm.trans (isoClass_out ε)

variable {S}

/-- The classes of the elements whose object has degree `d` are the classes over the classes of
degree `d`. -/
theorem setOf_degree_elements (deg : Y → ℕ) (hdeg : ∀ {y y' : Y}, (y ⟶ y') → deg y' = deg y)
    (d : ℕ) (hT : {κ : IsoClasses Y | deg κ.out = d}.Finite) :
    {ε : IsoClasses S.Elements | deg ε.out.obj = d} =
      ↑(open Classical in hT.toFinset.biUnion (classesOver S)) := by
  classical
  ext ε
  rw [Set.mem_ofPred_eq, Finset.coe_biUnion]
  simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_iUnion, exists_prop,
    mem_classesOver]
  constructor
  · intro h
    exact ⟨isoClass ε.out.obj, (hdeg (nonempty_hom_out ε.out.obj).some).symm.trans h, rfl⟩
  · rintro ⟨κ, hκ, rfl⟩
    exact (hdeg (nonempty_hom_out ε.out.obj).some).trans hκ

/-- **Finiteness of a category of elements**: if `Y` has finitely many classes of degree `d`, the
elements whose object has degree `d` have finitely many classes. -/
theorem finite_setOf_degree_elements (deg : Y → ℕ)
    (hdeg : ∀ {y y' : Y}, (y ⟶ y') → deg y' = deg y) (d : ℕ)
    (hT : {κ : IsoClasses Y | deg κ.out = d}.Finite) :
    {ε : IsoClasses S.Elements | deg ε.out.obj = d}.Finite := by
  rw [setOf_degree_elements deg hdeg d hT]
  exact Finset.finite_toSet _

omit [Field k] in
/-- A valued groupoid on the elements of `S` whose degree is a degree of the object is finite in
each degree when the base is. -/
theorem finiteInEachDegree_elements {A : Type*} (Z : ValuedGroupoid k A S.Elements) (deg : Y → ℕ)
    (hdeg : ∀ {y y' : Y}, (y ⟶ y') → deg y' = deg y) (hZ : ∀ e, Z.degree e = deg e.obj)
    (hT : ∀ d, {κ : IsoClasses Y | deg κ.out = d}.Finite) : Z.FiniteInEachDegree := fun d => by
  simp only [hZ]
  exact finite_setOf_degree_elements deg hdeg d (hT d)

variable [∀ y y' : Y, Finite (y ⟶ y')]

/-- **The fibred sum over one class**: for `φ` constant on isomorphic elements, the sum of
`φ(e)/|Aut e|` over the classes of elements over `[y]` is `(1/|Aut y|) ∑_{s ∈ S(y)} φ(y, s)`. -/
theorem sum_classesOver [CharZero k] {M : Type*} [AddCommGroup M] [Module k M]
    (φ : S.Elements → M) (hφ : ∀ {e e' : S.Elements}, (e ⟶ e') → φ e' = φ e) (κ : IsoClasses Y) :
    ∑ ε ∈ classesOver S κ, (Nat.card (ε.out ⟶ ε.out) : k)⁻¹ • φ ε.out =
      (Nat.card (κ.out ⟶ κ.out) : k)⁻¹ • ∑ s : S.obj κ.out, φ (S.elementsMk κ.out s) := by
  classical
  set y := κ.out
  have hmaps : ∀ s ∈ (Finset.univ : Finset (S.obj y)),
      isoClass (S.elementsMk y s) ∈ classesOver S κ :=
    fun s _ => Finset.mem_image_of_mem _ (Finset.mem_univ s)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ε hε => ?_
  have hiff : ∀ s : S.obj y,
      isoClass (S.elementsMk y s) = ε ↔ Nonempty (ε.out ⟶ S.elementsMk y s) := fun s => by
    rw [← isoClass_eq_iff, isoClass_out, eq_comm]
  have hterm : ∀ s ∈ Finset.univ.filter fun s : S.obj y => isoClass (S.elementsMk y s) = ε,
      φ (S.elementsMk y s) = φ ε.out := fun s hs =>
    hφ ((hiff s).1 (Finset.mem_filter.1 hs).2).some
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  obtain ⟨g⟩ := isoClass_eq_iff.1 (((mem_classesOver S).1 hε).trans (isoClass_out κ).symm)
  have hcard : (Finset.univ.filter fun s : S.obj y => isoClass (S.elementsMk y s) = ε).card =
      Nat.card {s : S.obj y // Nonempty (ε.out ⟶ S.elementsMk y s)} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hiff)
  have hcount : ((Finset.univ.filter fun s : S.obj y => isoClass (S.elementsMk y s) = ε).card : k) *
      Nat.card (ε.out ⟶ ε.out) = Nat.card (y ⟶ y) := by
    rw [hcard]
    exact_mod_cast natCard_iso_mul_natCard_aut S ε.out g
  have : Nonempty (y ⟶ y) := ⟨𝟙 _⟩
  have hy : (Nat.card (y ⟶ y) : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [← hcount] at hy ⊢
  rw [mul_inv, mul_comm _ (Nat.card (ε.out ⟶ ε.out) : k)⁻¹, mul_assoc,
    inv_mul_cancel₀ (left_ne_zero_of_mul hy), mul_one]

/-- **The fibred sum** (the step *Orbits* of the proof of Theorem 3.15): for `φ` constant on
isomorphic elements, the sum of `φ(e)/|Aut e|` over the classes of the elements whose object has
degree `d` is the sum over the classes `[y]` of degree `d` of `(1/|Aut y|) ∑_{s ∈ S(y)} φ(y, s)`. -/
theorem finsum_elements [CharZero k] {M : Type*} [AddCommGroup M] [Module k M] (deg : Y → ℕ)
    (hdeg : ∀ {y y' : Y}, (y ⟶ y') → deg y' = deg y) (φ : S.Elements → M)
    (hφ : ∀ {e e' : S.Elements}, (e ⟶ e') → φ e' = φ e) (d : ℕ)
    (hT : {κ : IsoClasses Y | deg κ.out = d}.Finite) :
    ∑ᶠ (ε : IsoClasses S.Elements) (_ : ε ∈ {ε : IsoClasses S.Elements | deg ε.out.obj = d}),
        (Nat.card (ε.out ⟶ ε.out) : k)⁻¹ • φ ε.out =
      ∑ᶠ (κ : IsoClasses Y) (_ : κ ∈ {κ : IsoClasses Y | deg κ.out = d}),
        (Nat.card (κ.out ⟶ κ.out) : k)⁻¹ • ∑ s : S.obj κ.out, φ (S.elementsMk κ.out s) := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_degree_elements deg hdeg d hT),
    finsum_mem_eq_finite_toFinset_sum _ hT]
  have hset : (finite_setOf_degree_elements deg hdeg d hT).toFinset =
      hT.toFinset.biUnion (classesOver S) := by
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset, setOf_degree_elements deg hdeg d hT]
  rw [hset, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun κ _ => sum_classesOver φ hφ κ
  · intro κ _ κ' _ hne
    refine Finset.disjoint_left.2 fun ε h h' => hne ?_
    rw [← (mem_classesOver S).1 h, (mem_classesOver S).1 h']

/-- **The series of a category of elements** read off the base: for a valued groupoid `Z` on the
elements of `S` whose degree is a degree `deg` of the object, finite in each degree, the
coefficient of degree `d` is the sum over the classes `[y]` of degree `d` of
`(1/|Aut y|) ∑_{s ∈ S(y)} w(y, s) v(y, s)`. -/
theorem coeff_algebraSeries_elements [CharZero k] {A : Type*} [CommRing A] [Algebra k A]
    (Z : ValuedGroupoid k A S.Elements) (deg : Y → ℕ)
    (hdeg : ∀ {y y' : Y}, (y ⟶ y') → deg y' = deg y) (hZ : ∀ e, Z.degree e = deg e.obj) (d : ℕ)
    (hT : {κ : IsoClasses Y | deg κ.out = d}.Finite) :
    PowerSeries.coeff d Z.algebraSeries =
      ∑ᶠ (κ : IsoClasses Y) (_ : κ ∈ {κ : IsoClasses Y | deg κ.out = d}),
        (Nat.card (κ.out ⟶ κ.out) : k)⁻¹ •
          ∑ s : S.obj κ.out, Z.weight (S.elementsMk κ.out s) • Z.value (S.elementsMk κ.out s) := by
  rw [Z.coeff_algebraSeries, ← finsum_elements deg hdeg (fun e => Z.weight e • Z.value e)
    (fun f => by rw [Z.weight_eq_of_hom f, Z.value_eq_of_hom f]) d hT]
  simp only [hZ, ValuedGroupoid.algebraTerm, smul_smul, div_eq_mul_inv, mul_comm]

end Elements

end Contraction
