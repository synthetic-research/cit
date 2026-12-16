import TranscendentalSyntaxMathlib.Algebra.PowerSeries
import TranscendentalSyntaxMathlib.Lists.Families.Components

/-!
# Copies

The contraction paper at a38b294d, Section 6, Lemma 6.6 (copies):
`e^{S_P} = ∑_m w^m z^{n·m} C_m / m!`, where `C_m` is the configuration of `m_i` copies of each
clause `C_i`, renamed apart.

This module proves it in sequence form. A sequence `σ` of `N` indices labels the instances
`(σ t, t)` for `t < N` (`instancesOf`); its degree is `∑ₜ n_{σ t}` and its weight
`w^σ = ∏ₜ w_{σ t}`. In degree `d`,
`[z^d] e^{S_P} = ∑_{N ≤ d} (1/N!) ∑_σ w^σ C_{V_σ}`, over the sequences `σ` of `N` indices of
total degree `d`, where `C_{V_σ}` is the configuration of the occurrences of the instances of `σ`
(`coeff_seriesExp_programme`). Grouping the sequences by their multiplicities `m` gives the
paper's form, since `N!/m!` sequences have multiplicities `m`; the proof of Theorem 6.4 here uses
the sequence form directly. With Proposition 5.2, `[z^d] E_A[e^{S_P}]` sums, in the same way, the
residuals of the closed solvable matchings of the occurrences (`coeff_expectation_seriesExp`).
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries
open MonoidAlgebra (single)

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v}

/-- The instance at position `t` of a sequence of indices: `(σ t, t)`. -/
def instanceAt {N : ℕ} (σ : Fin N → I) : Fin N ↪ I × ℕ :=
  ⟨fun t => (σ t, t), fun _ _ h => Fin.ext (Prod.ext_iff.1 h).2⟩

/-- The instances labelled by a sequence of indices: `(σ t, t)` for `t < N`. -/
def instancesOf {N : ℕ} (σ : Fin N → I) : Finset (I × ℕ) := Finset.univ.map (instanceAt σ)

theorem mem_instancesOf {N : ℕ} {σ : Fin N → I} {v : I × ℕ} :
    v ∈ instancesOf σ ↔ ∃ t : Fin N, (σ t, (t : ℕ)) = v := by
  simp only [instancesOf, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

namespace Family

variable (P : Family k Symbol I)

theorem finite_upTo (d : ℕ) : {i | P.degree i ≤ d}.Finite :=
  ((Set.finite_le_nat d).biUnion fun n _ => P.finite_degree n).subset fun i hi =>
    Set.mem_biUnion (x := P.degree i) hi rfl

/-- The indices of degree at most `d`. -/
noncomputable def upTo (d : ℕ) : Finset I := (P.finite_upTo d).toFinset

theorem mem_upTo {d : ℕ} {i : I} : i ∈ P.upTo d ↔ P.degree i ≤ d := by
  rw [upTo, Set.Finite.mem_toFinset]
  exact Iff.rfl

/-- The sequences of `N` indices in `J` of total degree `d`. -/
noncomputable def sequencesIn (J : Finset I) (N d : ℕ) : Finset (Fin N → I) :=
  open Classical in (Fintype.piFinset fun _ => J).filter fun σ => ∑ t, P.degree (σ t) = d

/-- The sequences of `N` indices of total degree `d`. -/
noncomputable def sequences (N d : ℕ) : Finset (Fin N → I) := P.sequencesIn (P.upTo d) N d

theorem mem_sequencesIn {J : Finset I} {N d : ℕ} {σ : Fin N → I} :
    σ ∈ P.sequencesIn J N d ↔ (∀ t, σ t ∈ J) ∧ ∑ t, P.degree (σ t) = d := by
  classical
  simp [sequencesIn]

theorem mem_sequences {N d : ℕ} {σ : Fin N → I} :
    σ ∈ P.sequences N d ↔ ∑ t, P.degree (σ t) = d := by
  rw [sequences, mem_sequencesIn]
  refine ⟨fun h => h.2, fun hd => ⟨fun t => P.mem_upTo.2 ?_, hd⟩⟩
  rw [← hd]
  exact Finset.single_le_sum (f := fun t => P.degree (σ t)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ t)

/-- Any set of indices containing those of degree at most `d` gives the same sequences. -/
theorem sequencesIn_eq {J : Finset I} {N d : ℕ} (hJ : P.upTo d ⊆ J) :
    P.sequencesIn J N d = P.sequences N d := by
  ext σ
  rw [mem_sequencesIn, mem_sequences]
  refine ⟨fun h => h.2, fun hd => ⟨fun t => hJ (P.mem_upTo.2 ?_), hd⟩⟩
  rw [← hd]
  exact Finset.single_le_sum (f := fun t => P.degree (σ t)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ t)

/-- A sequence of `N` indices has degree at least `N`. -/
theorem le_degree_sequence {N : ℕ} (σ : Fin N → I) : N ≤ ∑ t, P.degree (σ t) := by
  calc N = ∑ _t : Fin N, 1 := by simp
    _ ≤ ∑ t, P.degree (σ t) := Finset.sum_le_sum fun t _ => P.one_le_degree _

theorem sequences_eq_empty {N d : ℕ} (h : d < N) : P.sequences N d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun σ hσ => ?_
  have := P.le_degree_sequence σ
  rw [P.mem_sequences.1 hσ] at this
  omega

variable [Field k]

/-- `∑_σ w^σ f(V_σ)`, over the sequences `σ` of `N` indices of total degree `d`. -/
noncomputable def sequenceSum (f : Finset (I × ℕ) → ConfigurationAlgebra k Symbol) (N d : ℕ) :
    ConfigurationAlgebra k Symbol :=
  ∑ σ ∈ P.sequences N d, (∏ t, P.weight (σ t)) • f (instancesOf σ)

/-- The labelled sum `∑_{N ≤ d} (1/N!) ∑_σ w^σ f(V_σ)`, over the sequences `σ` of `N` indices
of total degree `d`. -/
noncomputable def labelledSum (f : Finset (I × ℕ) → ConfigurationAlgebra k Symbol) (d : ℕ) :
    ConfigurationAlgebra k Symbol :=
  ∑ N ∈ Finset.range (d + 1), (N.factorial : k)⁻¹ • P.sequenceSum f N d

theorem sequenceSum_eq_zero (f : Finset (I × ℕ) → ConfigurationAlgebra k Symbol) {N d : ℕ}
    (h : d < N) : P.sequenceSum f N d = 0 := by
  rw [sequenceSum, P.sequences_eq_empty h, Finset.sum_empty]

/-- The labelled sum can run over any range of lengths past the degree. -/
theorem labelledSum_eq_of_le (f : Finset (I × ℕ) → ConfigurationAlgebra k Symbol) {d D : ℕ}
    (h : d ≤ D) : P.labelledSum f d =
      ∑ N ∈ Finset.range (D + 1), (N.factorial : k)⁻¹ • P.sequenceSum f N d := by
  rw [labelledSum]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun N _ hN => ?_
  rw [P.sequenceSum_eq_zero f (by simpa using hN), smul_zero]

theorem constantCoeff_programme : constantCoeff P.programme = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, programme, coeff_mk]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.Finite.mem_toFinset] at hi
  have h0 : P.degree i = 0 := hi
  have := P.one_le_degree i
  omega

/-- The programme of the indices of `J`. -/
noncomputable def programmeOn (J : Finset I) : PowerSeries (ConfigurationAlgebra k Symbol) :=
  ∑ i ∈ J, C (single (Configuration.mk (P.clause i)) (P.weight i)) * X ^ P.degree i

theorem trunc_programme (d : ℕ) :
    trunc (d + 1) P.programme = trunc (d + 1) (P.programmeOn (P.upTo d)) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hn
  · rw [programme, coeff_mk, programmeOn, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [← Finset.sum_filter]
    have hs : (P.finite_degree n).toFinset = (P.upTo d).filter fun i => n = P.degree i := by
      ext i
      rw [Set.Finite.mem_toFinset, Finset.mem_filter, P.mem_upTo]
      change P.degree i = n ↔ P.degree i ≤ d ∧ n = P.degree i
      omega
    rw [hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MonoidAlgebra.smul_single', mul_one]
  · rfl

theorem coeff_pow_programme (d j : ℕ) :
    coeff d (P.programme ^ j) = coeff d (P.programmeOn (P.upTo d) ^ j) := by
  have key : trunc (d + 1) (P.programme ^ j) = trunc (d + 1) (P.programmeOn (P.upTo d) ^ j) := by
    rw [← trunc_trunc_pow, trunc_programme, trunc_trunc_pow]
  have := congrArg (fun p => p.coeff d) key
  simpa [coeff_trunc] using this

end Family

/-! ## The configuration of the occurrences of a set of instances -/

namespace Configuration

/-- Renaming a family injectively does not change its configuration. -/
theorem ofFamily_rename_of_injective {ι : Type*} [Fintype ι] {f : ℕ → ℕ}
    (hf : Function.Injective f) (e : ι → Item Symbol) :
    ofFamily (fun i => (e i).rename f) = ofFamily e := by
  classical
  let S : Finset ℕ := Finset.univ.biUnion fun i => (e i).vars.toFinset
  obtain ⟨σ, hσ, -⟩ := exists_perm_extend (S := S) (V := S ∪ S.image f) (f := f)
    Finset.subset_union_left (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem f hx))
    (hf.injOn)
  rw [← ofFamily_rename σ e]
  congr 1
  funext i
  refine Item.rename_congr fun x hx => (hσ x ?_).symm
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, List.mem_toFinset.2 hx⟩

theorem ofFamily_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (e : ι → Item Symbol) :
    ofFamily e = 1 := by
  rw [ofFamily, Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, one_def]
  rfl

end Configuration

namespace Family

variable (P : Family k Symbol I) [DecidableEq I]

theorem ofFamily_occurrences_singleton (v : I × ℕ) :
    ofFamily (fun o : P.occurrences {v} => P.item o) = Configuration.mk (P.clause v.1) := by
  have hmem : ∀ p : Fin (P.clause v.1).length, (v, (p : ℕ)) ∈ P.occurrences {v} := fun p =>
    P.mem_occurrences.2 ⟨Finset.mem_singleton_self v, p.2⟩
  let β : Fin (P.clause v.1).length ≃ P.occurrences {v} :=
    Equiv.ofBijective (fun p => ⟨(v, p), hmem p⟩) ⟨fun p q h => by
      have := congrArg (fun o : P.occurrences {v} => (o : (I × ℕ) × ℕ).2) h
      exact Fin.ext this, fun o => by
      obtain ⟨h₁, h₂⟩ := P.mem_occurrences.1 o.2
      rw [Finset.mem_singleton] at h₁
      rw [h₁] at h₂
      exact ⟨⟨o.1.2, h₂⟩, Subtype.ext (Prod.ext h₁.symm rfl)⟩⟩
  rw [← ofFamily_comp_equiv β, ← ofFamily_fin, ← ofFamily_rename_of_injective
    (f := Nat.pair (P.code v)) (fun x y h => (Nat.pair_eq_pair.1 h).2) (P.clause v.1).get]
  congr 1
  funext p
  change P.item (v, (p : ℕ)) = _
  rw [item, List.getD_eq_getElem _ _ p.2, List.get_eq_getElem]

theorem occurrences_empty : P.occurrences ∅ = ∅ := by
  simp [occurrences]

/-- The configuration of the occurrences of a set of instances is the product of the
configurations of their clauses: different instances share no variable. -/
theorem ofFamily_occurrences (V : Finset (I × ℕ)) :
    ofFamily (fun o : P.occurrences V => P.item o) = ∏ v ∈ V, Configuration.mk (P.clause v.1) := by
  induction V using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have : IsEmpty (P.occurrences ∅) :=
      ⟨fun o => Finset.notMem_empty _ (P.mem_occurrences.1 o.2).1⟩
    exact ofFamily_of_isEmpty _
  | insert v V hv ih =>
    rw [Finset.prod_insert hv, ← ih, ← P.ofFamily_occurrences_singleton v]
    have hdisj : Disjoint ({v} : Finset (I × ℕ)) V := Finset.disjoint_singleton_left.2 hv
    have hd : Disjoint (P.occurrences {v}) (P.occurrences V) := P.disjoint_occurrences hdisj
    have hU : P.occurrences (insert v V) = P.occurrences {v} ∪ P.occurrences V := by
      rw [Finset.insert_eq, occurrences_union]
    rw [← ofFamily_sum_elim]
    · rw [← ofFamily_comp_equiv ((Equiv.Finset.union _ _ hd).trans
        (Equiv.subtypeEquivRight fun o => by rw [hU]))
        (fun o : P.occurrences (insert v V) => P.item o)]
      congr 1
      funext x
      rcases x with x | x <;> rfl
    · rintro x ⟨o, ho⟩ ⟨o', ho'⟩
      exact P.apart_of_disjoint hdisj x ⟨o, o.2, ho⟩ ⟨o', o'.2, ho'⟩

theorem prod_mk_eq_ofFamily {N : ℕ} (σ : Fin N → I) :
    ∏ t, Configuration.mk (P.clause (σ t)) =
      ofFamily (fun o : P.occurrences (instancesOf σ) => P.item o) := by
  rw [ofFamily_occurrences, instancesOf, Finset.prod_map]
  rfl

variable [Field k]

theorem coeff_programmeOn_pow (J : Finset I) (d j : ℕ) :
    coeff d (P.programmeOn J ^ j) = ∑ σ ∈ P.sequencesIn J j d,
      (∏ t, P.weight (σ t)) • single (ofFamily fun o : P.occurrences (instancesOf σ) => P.item o) 1 := by
  classical
  rw [programmeOn, ← Fin.prod_const, Finset.prod_univ_sum, map_sum, sequencesIn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, coeff_C_mul_X_pow,
    MonoidAlgebra.prod_single, ← prod_mk_eq_ofFamily, MonoidAlgebra.smul_single', mul_one]
  simp only [eq_comm]

theorem coeff_pow_programme_eq (d j : ℕ) :
    coeff d (P.programme ^ j) = ∑ σ ∈ P.sequences j d,
      (∏ t, P.weight (σ t)) • single (ofFamily fun o : P.occurrences (instancesOf σ) => P.item o) 1 := by
  rw [coeff_pow_programme, coeff_programmeOn_pow]
  rfl

variable [CharZero k]

theorem algebraMap_mul_eq_smul (n : ℕ) (x : ConfigurationAlgebra k Symbol) :
    algebraMap ℚ (ConfigurationAlgebra k Symbol) (1 / n.factorial) * x =
      (n.factorial : k)⁻¹ • x := by
  rw [← Algebra.smul_def, ← algebraMap_smul k]
  congr 1
  simp

/-- **Lemma 6.6 (copies), sequence form.** In degree `d`, `e^{S_P}` is the labelled sum of the
configurations of the occurrences of the instances. -/
theorem coeff_seriesExp_programme (d : ℕ) :
    coeff d (seriesExp P.programme) =
      P.labelledSum (fun V => single (ofFamily fun o : P.occurrences V => P.item o) 1) d := by
  rw [coeff_seriesExp P.constantCoeff_programme, labelledSum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [algebraMap_mul_eq_smul, coeff_pow_programme_eq, sequenceSum]

/-- **Lemma 6.6 with Proposition 5.2.** In degree `d`, `E_A[e^{S_P}]` is the labelled sum of
the sums of the residuals of the closed solvable matchings of the occurrences. -/
theorem coeff_expectation_seriesExp (A : Set Symbol) (d : ℕ) :
    coeff d (expectation k A (seriesExp P.programme)) = P.labelledSum (P.closedSum A) d := by
  rw [coeff_expectation, coeff_seriesExp_programme, labelledSum, map_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [map_smul, sequenceSum, sequenceSum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, expectationMap_ofFamily_on]
  rfl

end Family

end Contraction
