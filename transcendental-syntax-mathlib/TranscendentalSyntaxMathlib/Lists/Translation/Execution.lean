import TranscendentalSyntaxMathlib.Lists.Families.Correspondence
import TranscendentalSyntaxMathlib.Lists.Translation.Interactions
import TranscendentalSyntax.Execution.Execution

/-!
# The weighted execution over the first paper's classes

The contraction paper at a38b294d, Definition 6.3 read through the paragraph after
Definition 6.2: the weighted execution of a family `P` on `A` sums over the isomorphism classes of
connected, solvable, closed interactions, and these are the classes of the first paper's
execution of `P` on `A` under closure (the first paper at f4bcd4dd, Definition 2.9: the accepted
interactions up to isomorphism, the core's `TranscendentalSyntax.Execution`, each class with the
resolvent of the representative the execution fixes, `Execution.resolvent`).

* **The classes** (`executionEquiv`): the classes of the first paper's execution of `P.clause` on
  `(· ∈ A)` under `Completion.closed` are the isomorphism classes of interactions of
  Definition 6.2 whose representatives are connected, solvable and closed. The bijection carries
  the resolvent of a class to the residual of its image, as configurations
  (`residual_executionEquiv`), and keeps the degree, the weight and the number of automorphisms
  (`degree_executionEquiv`, `weight_executionEquiv`, `autCard_executionEquiv`).
* **The weighted execution as a sum over these classes**
  (`Family.coeff_weightedExecution_eq_finsum`): in degree `d`, the coefficient of `Ex_A(P)` is the
  sum, over the classes `κ` of degree `d`, of `w(κ) / |Aut κ|` times the configuration of the
  resolvent `r_κ`. Finitely many classes have degree `d` (`Family.finite_classesOfDegree`), so the
  sum is a finite one (`Family.coeff_weightedExecution_eq_sum`). With Theorem 6.4
  (`Family.hide_programme`) the same holds for `H_A(S_P)`
  (`Family.coeff_hide_programme_eq_finsum`).

The degree, the weight and the number of automorphisms of a class (`Family.classDegree`,
`Family.classWeight`, `Family.classAutCard`) are read on the representative the execution fixes,
as for the resolvent; they do not depend on it (`Family.classDegree_mk`, `Family.classWeight_mk`,
`Family.classAutCard_mk`). The number of automorphisms is that of the isomorphisms on the instances
(`InstanceIso.autCard`, Definition 6.2's isomorphisms read on the first paper's interactions).

Only closure is treated here, the completion whose classes Definition 6.3 counts. The core's
`Completion.all` accepts the admissible solvable interactions, which are those whose translations
are connected and solvable (`Interaction.connected_solvable_ofSequence_iff`); structural
maximality (`Completion.maximal`) requires the literals that have a partner in the whole
programme, and Definition 6.2 has no counterpart of it.
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries
open MonoidAlgebra (single)

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v}

/-! ## The quantities of a class -/

namespace Family

variable (P : Family k Symbol I) (A : Set Symbol)

/-- The degree of a class of the first paper's execution under closure: the sum of the degrees of
the indices of the representative the execution fixes. -/
noncomputable def classDegree (κ : Execution P.clause (· ∈ A) .closed) : ℕ :=
  ((Execution.rep P.clause (· ∈ A) .closed κ).instances.map P.degree).sum

/-- The weight of a class: the product of the weights of the indices of its representative. -/
noncomputable def classWeight [CommMonoid k] (κ : Execution P.clause (· ∈ A) .closed) : k :=
  ((Execution.rep P.clause (· ∈ A) .closed κ).instances.map P.weight).prod

/-- The number of automorphisms of a class: that of its representative, as isomorphisms on the
instances. -/
noncomputable def classAutCard (κ : Execution P.clause (· ∈ A) .closed) : ℕ :=
  InstanceIso.autCard (Execution.rep P.clause (· ∈ A) .closed κ)

end Family

/-! ## The classes -/

variable [DecidableEq I] {P : Family k Symbol I} {A : Set Symbol}

omit [DecidableEq I] in
/-- Isomorphic interactions of the first paper whose links match literals have the same indices. -/
theorem indices_eq_of_isomorphic {δ δ' : TranscendentalSyntax.Interaction I}
    (h : LinksMatch P.clause (· ∈ A) δ) (h' : LinksMatch P.clause (· ∈ A) δ')
    (hi : TranscendentalSyntax.Interaction.Isomorphic δ δ') :
    (δ'.instances : Multiset I) = δ.instances := by
  classical
  obtain ⟨g⟩ := (Interaction.isomorphic_iff_ofSequence h h').1 hi
  rw [← Interaction.indices_ofSequence h, ← Interaction.indices_ofSequence h']
  exact g.indices_eq

/-- The interaction of Definition 6.2 of an accepted interaction of the first paper. -/
noncomputable def ofAccepted
    (δ : {δ : TranscendentalSyntax.Interaction I // δ.Accepted P.clause (· ∈ A) .closed}) :
    Contraction.Interaction P A :=
  Interaction.ofSequence δ.1 (linksMatch_of_admissible δ.2.admissible)

theorem ofAccepted_spec
    (δ : {δ : TranscendentalSyntax.Interaction I // δ.Accepted P.clause (· ∈ A) .closed}) :
    (ofAccepted δ).Connected ∧ (ofAccepted δ).Solvable ∧ (ofAccepted δ).Closed :=
  (Interaction.accepted_iff_ofSequence _).1 δ.2

/-- The class of Definition 6.2 of a class of the first paper's execution under closure. -/
noncomputable def executionClass (κ : Execution P.clause (· ∈ A) .closed) :
    Quotient (Interaction.isoSetoid P A) :=
  Quotient.lift (fun δ => Quotient.mk _ (ofAccepted δ))
    (fun δ δ' hi => Quotient.sound ((Interaction.isomorphic_iff_ofSequence _ _).1
      (show TranscendentalSyntax.Interaction.Isomorphic δ.1 δ'.1 from hi))) κ

omit [DecidableEq I] in
theorem iso_out_mk (Γ : Contraction.Interaction P A) :
    Nonempty (Contraction.Interaction.Iso (Quotient.mk (Interaction.isoSetoid P A) Γ).out Γ) :=
  Quotient.mk_out (s := Interaction.isoSetoid P A) Γ

/-- The representative of the class of a class `κ` is isomorphic to the translation of the
representative of `κ`. -/
theorem iso_executionClass (κ : Execution P.clause (· ∈ A) .closed) :
    Nonempty (Contraction.Interaction.Iso (executionClass κ).out
      (ofAccepted (Execution.out P.clause (· ∈ A) .closed κ))) := by
  have hκ : executionClass κ =
      Quotient.mk _ (ofAccepted (Execution.out P.clause (· ∈ A) .closed κ)) := by
    conv_lhs => rw [← Execution.mk_out P.clause (· ∈ A) .closed κ]
    rfl
  rw [hκ]
  exact iso_out_mk _

theorem executionClass_spec (κ : Execution P.clause (· ∈ A) .closed) :
    (executionClass κ).out.Connected ∧ (executionClass κ).out.Solvable ∧
      (executionClass κ).out.Closed := by
  obtain ⟨f⟩ := iso_executionClass κ
  obtain ⟨hc, hs, hcl⟩ := ofAccepted_spec (Execution.out P.clause (· ∈ A) .closed κ)
  exact ⟨f.connected_iff.1 hc, f.solvable_iff.1 hs, f.closed_iff.1 hcl⟩

/-- **The classes.** The classes of the first paper's execution of `P` on `A` under closure are
the isomorphism classes of connected, solvable, closed interactions of Definition 6.2. -/
noncomputable def executionEquiv : Execution P.clause (· ∈ A) .closed ≃
    {q : Quotient (Interaction.isoSetoid P A) //
      q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed} where
  toFun κ := ⟨executionClass κ, executionClass_spec κ⟩
  invFun q := Execution.mk P.clause (· ∈ A) .closed (Interaction.toSequence q.1.out)
    (Interaction.accepted_toSequence_iff.2 q.2)
  left_inv κ := by
    obtain ⟨δ, rfl⟩ := Quotient.exists_rep κ
    obtain ⟨f⟩ := iso_out_mk (ofAccepted δ)
    refine Quotient.sound ?_
    exact (Interaction.isomorphic_iff_ofSequence (Interaction.linksMatch_toSequence _)
      (linksMatch_of_admissible δ.2.admissible)).2 ⟨(Interaction.isoOfSequence _).symm.trans f⟩
  right_inv q := by
    obtain ⟨q, hq⟩ := q
    refine Subtype.ext ?_
    show Quotient.mk _ (ofAccepted ⟨Interaction.toSequence q.out, _⟩) = q
    conv_rhs => rw [← Quotient.out_eq q]
    exact Quotient.sound ⟨(Interaction.isoOfSequence q.out).symm⟩

theorem executionEquiv_apply (κ : Execution P.clause (· ∈ A) .closed) :
    (executionEquiv κ : Quotient (Interaction.isoSetoid P A)) = executionClass κ := rfl

/-- **The resolvent is the residual**, as configurations. -/
theorem residual_executionEquiv [DecidableEq Symbol] (κ : Execution P.clause (· ∈ A) .closed) :
    (executionEquiv κ : Quotient (Interaction.isoSetoid P A)).out.residual =
      Configuration.mk (Execution.resolvent P.clause (· ∈ A) .closed κ) := by
  obtain ⟨f⟩ := iso_executionClass κ
  have hs := (executionClass_spec κ).2.1
  rw [executionEquiv_apply, ← f.residual_eq_of_solvable hs]
  exact Interaction.residual_ofSequence _ (Execution.rep_accepted P.clause (· ∈ A) .closed κ).solvable

theorem degree_executionEquiv (κ : Execution P.clause (· ∈ A) .closed) :
    (executionEquiv κ : Quotient (Interaction.isoSetoid P A)).out.degree = P.classDegree A κ := by
  obtain ⟨f⟩ := iso_executionClass κ
  rw [executionEquiv_apply, ← f.degree_eq]
  exact Interaction.degree_ofSequence _

theorem weight_executionEquiv [CommMonoid k] (κ : Execution P.clause (· ∈ A) .closed) :
    (executionEquiv κ : Quotient (Interaction.isoSetoid P A)).out.weight = P.classWeight A κ := by
  obtain ⟨f⟩ := iso_executionClass κ
  rw [executionEquiv_apply, ← f.weight_eq]
  exact Interaction.weight_ofSequence _

theorem autCard_executionEquiv (κ : Execution P.clause (· ∈ A) .closed) :
    (executionEquiv κ : Quotient (Interaction.isoSetoid P A)).out.autCard =
      P.classAutCard A κ := by
  obtain ⟨f⟩ := iso_executionClass κ
  rw [executionEquiv_apply, ← f.autCard_eq]
  exact Interaction.autCard_ofSequence _

/-! ## The quantities of a class do not depend on its representative -/

namespace Family

omit [DecidableEq I] in
theorem instances_rep_mk {δ : TranscendentalSyntax.Interaction I}
    (h : δ.Accepted P.clause (· ∈ A) .closed) :
    ((Execution.rep P.clause (· ∈ A) .closed
      (Execution.mk P.clause (· ∈ A) .closed δ h)).instances : Multiset I) = δ.instances :=
  open scoped Classical in indices_eq_of_isomorphic (linksMatch_of_admissible h.admissible)
    (linksMatch_of_admissible (Execution.rep_accepted P.clause (· ∈ A) .closed _).admissible)
    (Execution.isomorphic_rep P.clause (· ∈ A) .closed δ h)

omit [DecidableEq I] in
theorem classDegree_mk {δ : TranscendentalSyntax.Interaction I}
    (h : δ.Accepted P.clause (· ∈ A) .closed) :
    P.classDegree A (Execution.mk P.clause (· ∈ A) .closed δ h) =
      (δ.instances.map P.degree).sum := by
  rw [classDegree, ← Multiset.sum_coe, ← Multiset.map_coe, instances_rep_mk h, Multiset.map_coe,
    Multiset.sum_coe]

omit [DecidableEq I] in
theorem classWeight_mk [CommMonoid k] {δ : TranscendentalSyntax.Interaction I}
    (h : δ.Accepted P.clause (· ∈ A) .closed) :
    P.classWeight A (Execution.mk P.clause (· ∈ A) .closed δ h) =
      (δ.instances.map P.weight).prod := by
  rw [classWeight, ← Multiset.prod_coe, ← Multiset.map_coe, instances_rep_mk h, Multiset.map_coe,
    Multiset.prod_coe]

omit [DecidableEq I] in
theorem classAutCard_mk {δ : TranscendentalSyntax.Interaction I}
    (h : δ.Accepted P.clause (· ∈ A) .closed) :
    P.classAutCard A (Execution.mk P.clause (· ∈ A) .closed δ h) = InstanceIso.autCard δ :=
  (InstanceIso.autCard_eq_of_isomorphic (linksMatch_of_admissible h.admissible).linksAtInstances
    (linksMatch_of_admissible
      (Execution.rep_accepted P.clause (· ∈ A) .closed _).admissible).linksAtInstances
    (Execution.isomorphic_rep P.clause (· ∈ A) .closed δ h))

/-! ## The weighted execution over the classes -/

variable (P A)

omit [DecidableEq I] in
/-- Finitely many classes of the first paper's execution under closure have degree `d`. -/
theorem finite_classesOfDegree (d : ℕ) :
    {κ : Execution P.clause (· ∈ A) .closed | P.classDegree A κ = d}.Finite := by
  classical
  have h := (Labelled.finite_classes (P := P) (A := A) d).preimage
    (f := fun κ : Execution P.clause (· ∈ A) .closed =>
      (executionEquiv κ : Quotient (Interaction.isoSetoid P A)))
    (fun κ _ κ' _ he => executionEquiv.injective (Subtype.ext he))
  refine h.subset fun κ hκ => ?_
  have hd : P.classDegree A κ = d := hκ
  obtain ⟨hc, hs, hcl⟩ := (executionEquiv κ).2
  exact ⟨hc, hs, hcl, (degree_executionEquiv κ).trans hd⟩

variable [Field k] [CharZero k] [DecidableEq Symbol]

/-- **The weighted execution over the first paper's classes.** In degree `d`, the coefficient of
`Ex_A(P)` (Definition 6.3) is the sum over the classes `κ` of degree `d` of the first paper's
execution under closure of `w(κ) / |Aut κ|` times the configuration of the resolvent of `κ`. -/
theorem coeff_weightedExecution_eq_finsum (d : ℕ) :
    coeff d (P.weightedExecution A) = ∑ᶠ κ : Execution P.clause (· ∈ A) .closed,
      if P.classDegree A κ = d then
        (P.classWeight A κ / (P.classAutCard A κ : k)) •
          single (Configuration.mk (Execution.resolvent P.clause (· ∈ A) .closed κ)) (1 : k)
      else 0 := by
  classical
  rw [← finsum_comp_equiv (executionEquiv (P := P) (A := A)).symm]
  have hterm : ∀ x : {q : Quotient (Interaction.isoSetoid P A) //
      q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed},
      (if P.classDegree A (executionEquiv.symm x) = d then
        (P.classWeight A (executionEquiv.symm x) / (P.classAutCard A (executionEquiv.symm x) : k)) •
          single (Configuration.mk
            (Execution.resolvent P.clause (· ∈ A) .closed (executionEquiv.symm x))) (1 : k)
      else 0) =
      if x.1.out.degree = d then
        (x.1.out.weight / (x.1.out.autCard : k)) • single x.1.out.residual (1 : k)
      else 0 := by
    intro x
    have hx : executionEquiv (executionEquiv.symm x) = x := Equiv.apply_symm_apply _ x
    rw [← degree_executionEquiv, ← weight_executionEquiv, ← autCard_executionEquiv,
      ← residual_executionEquiv, hx]
  rw [finsum_congr hterm, Family.weightedExecution, coeff_mk]
  refine ((finsum_subtype_eq_finsum_cond
    (f := fun q : Quotient (Interaction.isoSetoid P A) => if q.out.degree = d then
      (q.out.weight / (q.out.autCard : k)) • single q.out.residual (1 : k) else 0)
    (fun q => q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed)).trans
    (finsum_congr fun q => ?_)).symm
  rw [finsum_eq_if]
  by_cases hc : q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed
  · rw [ite_eq_left hc]
    by_cases hd : q.out.degree = d
    · rw [ite_eq_left hd, ite_eq_left (show q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧
        q.out.degree = d from ⟨hc.1, hc.2.1, hc.2.2, hd⟩)]
    · rw [ite_eq_right hd, ite_eq_right (show ¬(q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧
        q.out.degree = d) from fun h => hd h.2.2.2)]
  · rw [ite_eq_right hc, ite_eq_right (show ¬(q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧
      q.out.degree = d) from fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]

/-- **The weighted execution over the first paper's classes**, as a finite sum: over the classes
of degree `d`. -/
theorem coeff_weightedExecution_eq_sum (d : ℕ) :
    coeff d (P.weightedExecution A) = ∑ κ ∈ (finite_classesOfDegree P A d).toFinset,
      (P.classWeight A κ / (P.classAutCard A κ : k)) •
        single (Configuration.mk (Execution.resolvent P.clause (· ∈ A) .closed κ)) (1 : k) := by
  rw [coeff_weightedExecution_eq_finsum,
    finsum_eq_sum_of_support_subset _ (s := (finite_classesOfDegree P A d).toFinset) ?_]
  · refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [Set.Finite.mem_toFinset] at hκ
    exact ite_eq_left hκ
  · intro κ hκ
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hκ (ite_eq_right h)

omit [DecidableEq I] in
/-- **The same for hiding**, by Theorem 6.4: in degree `d`, the coefficient of `H_A(S_P)` is the
sum over the classes of degree `d` of the first paper's execution under closure. -/
theorem coeff_hide_programme_eq_finsum (d : ℕ) :
    coeff d (hide k A P.programme) = ∑ᶠ κ : Execution P.clause (· ∈ A) .closed,
      if P.classDegree A κ = d then
        (P.classWeight A κ / (P.classAutCard A κ : k)) •
          single (Configuration.mk (Execution.resolvent P.clause (· ∈ A) .closed κ)) (1 : k)
      else 0 := by
  classical
  rw [P.hide_programme A, coeff_weightedExecution_eq_finsum]

end Family

end Contraction
