import TranscendentalSyntaxMathlib.Lists.Families.Correspondence

/-!
# The interaction measurement and the free action

The contraction paper at a38b294d, Section 9.

* **Definition 9.1.** The interaction measurement `M_A(S, T) = ε(H_A(S + T))` of two programmes
  (`measurement`), equal to `log ε(E_A[e^{S + T}])` (`measurement_eq_seriesLog`), without constant
  term (`constantCoeff_measurement`).
* **The remark after Definition 9.1.** By Theorem 6.4, the measurement of the programmes of two
  families `P` and `Q` is the augmentation of the weighted execution of the family `P + Q`
  (`Family.sum`, `Family.measurement_programme`); in degree `d` it sums `w(Γ)/|Aut Γ|` over the
  classes of connected, solvable, closed interactions of degree `d`, whatever their residuals
  (`Family.coeff_measurement_programme`). With nonnegative real weights, its value at `z = 1`
  is `∑ w(Γ)/|Aut Γ|` over all these classes, in `[0, ∞]` (`Family.valueAtOne_measurement`): the
  number that Proposition 9.3 tests, which is not formalised here.
* **Lemma 9.2 (free action).** An automorphism of a connected interaction that fixes one instance
  is the identity (`Interaction.Iso.eq_refl_of_apply_eq`), so the number of automorphisms is at
  most the number of instances of any index that occurs (`Interaction.autCard_le`).
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries
open MonoidAlgebra (single)

universe u v w

/-! ## The measurement -/

section Measurement

variable (k : Type*) [Field k] [CharZero k] {Symbol : Type u}

/-- **Definition 9.1.** The *interaction measurement* of programmes `S` and `T` on `A`:
`M_A(S, T) = ε(H_A(S + T))`, the augmentation of the hiding of `A` in `S + T`. -/
noncomputable def measurement (A : Set Symbol) (S T : PowerSeries (ConfigurationAlgebra k Symbol)) :
    PowerSeries k :=
  seriesAugmentation (hide k A (S + T))

variable {k}

omit [CharZero k] in
theorem isProgramme_add {S T : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : IsProgramme S)
    (hT : IsProgramme T) : IsProgramme (S + T) := by
  rw [IsProgramme, map_add, hS, hT, add_zero]

/-- **Definition 9.1, second expression.** The augmentation is an algebra homomorphism, so it
commutes with the logarithm: `M_A(S, T) = log ε(E_A[e^{S + T}])`. -/
theorem measurement_eq_seriesLog (A : Set Symbol)
    {S T : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : IsProgramme S)
    (hT : IsProgramme T) :
    measurement k A S T =
      seriesLog (seriesAugmentation (expectation k A (seriesExp (S + T)))) :=
  map_seriesLog _ (constantCoeff_expectation_seriesExp A (isProgramme_add hS hT))

/-- **Definition 9.1.** The measurement lies in `z k[[z]]`. -/
theorem constantCoeff_measurement (A : Set Symbol)
    {S T : PowerSeries (ConfigurationAlgebra k Symbol)} (hS : IsProgramme S)
    (hT : IsProgramme T) : constantCoeff (measurement k A S T) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, measurement, seriesAugmentation, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_hide A (isProgramme_add hS hT), map_zero]

end Measurement

/-! ## The measurement of two families -/

namespace Family

variable {k : Type*} {Symbol : Type u} {I : Type v} {J : Type w}

/-- The family `P + Q`: the indices of `P` and those of `Q`, side by side. -/
def sum (P : Family k Symbol I) (Q : Family k Symbol J) : Family k Symbol (I ⊕ J) where
  clause := Sum.elim P.clause Q.clause
  degree := Sum.elim P.degree Q.degree
  weight := Sum.elim P.weight Q.weight
  one_le_degree := by
    rintro (i | j)
    exacts [P.one_le_degree i, Q.one_le_degree j]
  finite_degree d := by
    have h : {x : I ⊕ J | Sum.elim P.degree Q.degree x = d} =
        Sum.inl '' {i | P.degree i = d} ∪ Sum.inr '' {j | Q.degree j = d} := by
      ext (i | j) <;> simp
    rw [h]
    exact ((P.finite_degree d).image _).union ((Q.finite_degree d).image _)

/-- The family `P + Q` presents the programme `S_P + S_Q`. -/
theorem programme_sum [Field k] (P : Family k Symbol I) (Q : Family k Symbol J) :
    (P.sum Q).programme = P.programme + Q.programme := by
  refine PowerSeries.ext fun d => ?_
  have h : ((P.sum Q).finite_degree d).toFinset =
      (P.finite_degree d).toFinset.disjSum (Q.finite_degree d).toFinset := by
    ext (i | j) <;> simp [Family.sum]
  rw [programme, programme, programme, coeff_mk, map_add, coeff_mk, coeff_mk, h,
    Finset.sum_disjSum]
  rfl

variable [Field k] [CharZero k] [DecidableEq I] [DecidableEq J]

/-- **The remark after Definition 9.1.** By Theorem 6.4, the measurement of the programmes of
two families is the augmentation of the weighted execution of their sum. -/
theorem measurement_programme (P : Family k Symbol I) (Q : Family k Symbol J) (A : Set Symbol) :
    measurement k A P.programme Q.programme =
      seriesAugmentation ((P.sum Q).weightedExecution A) := by
  rw [measurement, ← programme_sum, hide_programme]

open Interaction Classical in
/-- **The remark after Definition 9.1.** In degree `d`, the measurement of the programmes of two
families is the total symmetry weight `∑ w(Γ)/|Aut Γ|` of the classes of connected, solvable,
closed interactions of degree `d` of their sum, whatever their residuals. -/
theorem coeff_measurement_programme (P : Family k Symbol I) (Q : Family k Symbol J)
    (A : Set Symbol) (d : ℕ) :
    coeff d (measurement k A P.programme Q.programme) =
      ∑ᶠ q : Quotient (isoSetoid (P.sum Q) A),
        if q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧ q.out.degree = d then
          q.out.weight / (q.out.autCard : k) else 0 := by
  classical
  rw [measurement_programme, seriesAugmentation, coeff_map, weightedExecution, coeff_mk]
  have hfin := Labelled.finite_classes (P := P.sum Q) (A := A) d
  have e : ⇑(augmentation k Symbol).toRingHom =
      ⇑(augmentation k Symbol).toLinearMap.toAddMonoidHom := rfl
  rw [e, AddMonoidHom.map_finsum _ (hfin.subset fun q hq => ?_)]
  · refine finsum_congr fun q => ?_
    split_ifs
    · simp
    · simp
  · by_contra h
    exact hq (ite_eq_right h)

end Family

/-! ## The free action -/

namespace Interaction

variable {k : Type*} {Symbol : Type u} {I : Type v} {P : Family k Symbol I} {A : Set Symbol}
  {Γ : Interaction P A}

theorem mem_of_linked {v w : I × ℕ} (h : Linked Γ.links v w) :
    v ∈ Γ.instances ∧ w ∈ Γ.instances := by
  obtain ⟨Q, hQ, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · rw [← h₁, ← h₂]
    exact Γ.mem_instances Q hQ
  · rw [← h₁, ← h₂]
    exact (Γ.mem_instances Q hQ).symm

/-- An automorphism that fixes an instance fixes the instances linked to it: it fixes the
positions of the instance, hence its links, hence their other ends. -/
theorem Iso.apply_eq_of_linked (f : Iso Γ Γ) {v w : Γ.instances} (hv : f.toEquiv v = v)
    (h : Linked Γ.links v w) : f.toEquiv w = w := by
  obtain ⟨Q, hQ, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · have hQ' : (((v : I × ℕ), Q.1.2), ((w : I × ℕ), Q.2.2)) ∈ Γ.links := by
      rw [← h₁, ← h₂]
      exact hQ
    have h' := (f.links_iff v w Q.1.2 Q.2.2).1 hQ'
    rw [hv] at h'
    have := Γ.isMatching.fst_inj _ hQ' _ h' rfl
    exact Subtype.ext (congrArg (fun Q => Q.2.1) this).symm
  · have hQ' : (((w : I × ℕ), Q.1.2), ((v : I × ℕ), Q.2.2)) ∈ Γ.links := by
      rw [← h₁, ← h₂]
      exact hQ
    have h' := (f.links_iff w v Q.1.2 Q.2.2).1 hQ'
    rw [hv] at h'
    have := Γ.isMatching.snd_inj _ hQ' _ h' rfl
    exact Subtype.ext (congrArg (fun Q => Q.1.1) this).symm

/-- **Lemma 9.2 (free action).** An automorphism of a connected interaction that fixes one
instance is the identity. -/
theorem Iso.eq_refl_of_apply_eq (hc : Γ.Connected) (f : Iso Γ Γ) {v : Γ.instances}
    (hv : f.toEquiv v = v) : f = Iso.refl Γ := by
  have key : ∀ u : I × ℕ, Relation.ReflTransGen (Linked Γ.links) v u →
      ∀ hu : u ∈ Γ.instances, f.toEquiv ⟨u, hu⟩ = ⟨u, hu⟩ := by
    intro u h
    induction h with
    | refl => exact fun _ => hv
    | tail _ hbc ih =>
      intro hc'
      exact f.apply_eq_of_linked (v := ⟨_, (mem_of_linked hbc).1⟩) (w := ⟨_, hc'⟩)
        (ih (mem_of_linked hbc).1) hbc
  exact Iso.ext (Equiv.ext fun w => key w (hc.2 v v.2 w w.2) w.2)

/-- Two automorphisms of a connected interaction that agree on one instance are equal. -/
theorem Iso.eq_of_apply_eq (hc : Γ.Connected) {f g : Iso Γ Γ} {v : Γ.instances}
    (h : f.toEquiv v = g.toEquiv v) : f = g := by
  have h' : (f.trans g.symm).toEquiv v = v := by
    show g.toEquiv.symm (f.toEquiv v) = v
    rw [h, Equiv.symm_apply_apply]
  have := congrArg (fun e : Iso Γ Γ => e.toEquiv) (Iso.eq_refl_of_apply_eq hc _ h')
  refine Iso.ext (Equiv.ext fun w => ?_)
  have hw := congrFun (congrArg DFunLike.coe this) w
  exact (Equiv.symm_apply_eq _).1 hw

/-- **Lemma 9.2 (free action), count.** A connected interaction has at most as many
automorphisms as it has instances of the index of any one of its instances. -/
theorem autCard_le [DecidableEq I] (hc : Γ.Connected) {v : I × ℕ} (hv : v ∈ Γ.instances) :
    Γ.autCard ≤ (Γ.instances.filter fun w => w.1 = v.1).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun f : Iso Γ Γ => (⟨f.toEquiv ⟨v, hv⟩, Finset.mem_filter.2 ⟨(f.toEquiv ⟨v, hv⟩).2,
      f.index_eq ⟨v, hv⟩⟩⟩ : (Γ.instances.filter fun w => w.1 = v.1))) fun f g h => ?_
  have h' : ((f.toEquiv ⟨v, hv⟩ : Γ.instances) : I × ℕ) = (g.toEquiv ⟨v, hv⟩ : Γ.instances) :=
    congrArg (fun x : (Γ.instances.filter fun w => w.1 = v.1) => (x : I × ℕ)) h
  exact Iso.eq_of_apply_eq hc (Subtype.ext h')

end Interaction

/-! ## The value at `z = 1` -/

namespace Family

variable {Symbol : Type u} {I : Type v} {J : Type w} [DecidableEq I] [DecidableEq J]
  {P : Family ℝ Symbol I} {Q : Family ℝ Symbol J}

omit [DecidableEq I] [DecidableEq J] in
theorem weight_nonneg (hP : ∀ i, 0 ≤ P.weight i) (hQ : ∀ j, 0 ≤ Q.weight j) {A : Set Symbol}
    (Γ : Interaction (P.sum Q) A) : 0 ≤ Γ.weight :=
  Finset.prod_nonneg fun v _ => by
    rcases v with ⟨i | j, n⟩
    exacts [hP i, hQ j]

open Interaction Classical in
/-- **The remark after Definition 9.1, at `z = 1`.** With nonnegative real weights, the
coefficients of the measurement of two families are nonnegative, and its value at `z = 1` is
`∑ w(Γ)/|Aut Γ|` over all the classes of connected, solvable, closed interactions of their sum,
in `[0, ∞]`. -/
theorem valueAtOne_measurement (hP : ∀ i, 0 ≤ P.weight i) (hQ : ∀ j, 0 ≤ Q.weight j)
    (A : Set Symbol) :
    valueAtOne (measurement ℝ A P.programme Q.programme) =
      ∑' q : Quotient (isoSetoid (P.sum Q) A),
        if q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed then
          ENNReal.ofReal (q.out.weight / q.out.autCard) else 0 := by
  have hw : ∀ q : Quotient (isoSetoid (P.sum Q) A), 0 ≤ q.out.weight / (q.out.autCard : ℝ) :=
    fun q => div_nonneg (weight_nonneg hP hQ _) (Nat.cast_nonneg _)
  have hcoeff : ∀ d, ENNReal.ofReal (coeff d (measurement ℝ A P.programme Q.programme)) =
      ∑' q : Quotient (isoSetoid (P.sum Q) A),
        if q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧ q.out.degree = d then
          ENNReal.ofReal (q.out.weight / q.out.autCard) else 0 := by
    intro d
    obtain ⟨s, hs⟩ := (Labelled.finite_classes (P := P.sum Q) (A := A) d).exists_finset
    rw [coeff_measurement_programme, finsum_eq_sum_of_support_subset _ (s := s) ?_,
      ENNReal.ofReal_sum_of_nonneg ?_, tsum_eq_sum (s := s) ?_]
    · refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    · intro q hq
      exact ite_eq_right fun h => absurd ((hs q).2 h) hq
    · intro q _
      split_ifs
      exacts [hw q, le_rfl]
    · intro q hq
      by_contra h
      exact hq (ite_eq_right fun h' => h ((hs q).2 h'))
  rw [valueAtOne]
  simp_rw [hcoeff]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun q => ?_
  by_cases hC : q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed
  · rw [tsum_eq_single q.out.degree fun d hd => ite_eq_right fun h => hd h.2.2.2.symm,
      ite_eq_left ⟨hC.1, hC.2.1, hC.2.2, rfl⟩, ite_eq_left hC]
  · rw [ite_eq_right hC]
    exact ENNReal.tsum_eq_zero.2 fun d => ite_eq_right fun h => hC ⟨h.1, h.2.1, h.2.2.1⟩

end Family

end Contraction
