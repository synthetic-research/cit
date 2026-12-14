import TranscendentalSyntax.Execution.GroundPairBasis
import TranscendentalSyntax.Execution.ResourceSplitScalar
import Contraction.QuantitativeProbeSeries
import Contraction.WeightedHiding.Adequacy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Quot

/-!
# Finite weighted symbolic reconstruction

A fresh ground instance of a pattern tests exactly its symbolic
subsumers, including sharing between endpoints of a packed pair.
On a finite family with one representative per mutual-instantiation
class, the resulting triangular sums determine cancellative weights.

This is the finite-coefficient part of CR3.B. It makes no claim about
cancellation at infinity, effective choice of fresh constants, or
arbitrary-test adequacy.
-/
namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax GroundBasis GroundSemantics
open scoped BigOperators ENNReal NNReal
universe v w
variable {Symbol : Type v} {M : Type w}

/-- A single fresh ground instance witnesses precisely subsumption. -/
theorem encode_instance_iff (e : Nat → Symbol)
    (he : ∀ x y, e x = e y → x = y) (s t : Term Symbol)
    (hs : ∀ x, e x ∉ symbols s) (ht : ∀ x, e x ∉ symbols t) :
    Instance (encode e s) t ↔ Instance s t := by
  constructor
  · rintro ⟨ρ,hρ⟩
    refine ⟨fun x => decode e (ρ x),?_⟩
    have hd := congrArg (decode e) hρ
    rw [decode_subst e t ρ ht, decode_encode e he s hs] at hd
    exact hd
  · intro h
    exact (show Instance (encode e s) s from ⟨_,rfl⟩).trans h

/-- Zeta sum over symbolic supersumers (or, at a ground point,
over the matching patterns). -/
noncomputable def zeta [AddCommMonoid M] (T : Finset (Term Symbol)) (a : Term Symbol → M)
    (s : Term Symbol) : M := by
  classical
  exact ∑ t ∈ T.filter (fun t => Instance s t), a t

theorem zeta_encode [AddCommMonoid M] (T : Finset (Term Symbol)) (a : Term Symbol → M)
    (s : Term Symbol) (e : Nat → Symbol)
    (he : ∀ x y, e x = e y → x = y)
    (hs : ∀ x, e x ∉ symbols s)
    (ht : ∀ t ∈ T, ∀ x, e x ∉ symbols t) :
    zeta T a (encode e s) = zeta T a s := by
  classical
  unfold zeta
  congr 1
  ext t
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1,(encode_instance_iff e he s t hs (ht t h.1)).mp h.2⟩,
    fun h => ⟨h.1,(encode_instance_iff e he s t hs (ht t h.1)).mpr h.2⟩⟩

/-- All the symbolic sums are recovered from ground observations. -/
theorem symbolic_zeta_of_ground [AddCommMonoid M] (fresh : FreshSupply Symbol)
    (T : Finset (Term Symbol)) (a b : Term Symbol → M)
    (h : ∀ x, GroundTerm x → zeta T a x = zeta T b x) :
    ∀ s, zeta T a s = zeta T b s := by
  classical
  intro s
  obtain ⟨e,he,hfresh⟩ := fresh (symbols s ++ T.toList.flatMap symbols)
  have hs : ∀ x, e x ∉ symbols s := fun x hx =>
    hfresh x (List.mem_append_left _ hx)
  have ht : ∀ t ∈ T, ∀ x, e x ∉ symbols t := by
    intro t hT x hx
    exact hfresh x (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨t,Finset.mem_toList.mpr hT,hx⟩))
  have hg : GroundTerm (encode e s) := ground_term_subst _ (fun _ _ => rfl) s
  rw [← zeta_encode T a s e he hs ht, ← zeta_encode T b s e he hs ht]
  exact h _ hg

/-- Finite triangular reconstruction: maximal disagreement cannot be
hidden by strictly more general patterns. No order on variable names
or arbitrary linear extension of the subsumption preorder is needed. -/
theorem zeta_injective_on [AddCancelCommMonoid M] (T : Finset (Term Symbol)) (a b : Term Symbol → M)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, Variant s t → s = t)
    (h : ∀ s ∈ T, zeta T a s = zeta T b s) :
    ∀ s ∈ T, a s = b s := by
  classical
  intro s hs
  by_contra hne
  let D := T.filter (fun t => a t ≠ b t)
  have hsD : s ∈ D.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hs,hne⟩)
  obtain ⟨t,ht,_⟩ := maximal_above D.toList s hsD
  have htD := Finset.mem_filter.mp (Finset.mem_toList.mp ht.1)
  let U := T.filter (fun u => Instance t u)
  have htU : t ∈ U := Finset.mem_filter.mpr ⟨htD.1,Instance.refl t⟩
  have he : ∑ u ∈ U.erase t, a u = ∑ u ∈ U.erase t, b u := by
    apply Finset.sum_congr rfl
    intro u hu
    obtain ⟨hut,huU⟩ := Finset.mem_erase.mp hu
    have huT := Finset.mem_filter.mp huU
    by_contra hneq
    have huD : u ∈ D.toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨huT.1,hneq⟩)
    exact hut ((hsep t htD.1 u huT.1 ⟨huT.2,ht.2 u huD huT.2⟩).symm)
  have hz := h t htD.1
  change (∑ u ∈ U, a u) = ∑ u ∈ U, b u at hz
  rw [← Finset.sum_erase_add U a htU, ← Finset.sum_erase_add U b htU, he] at hz
  exact htD.2 (add_left_cancel hz)

/-- Equality of all ground weights implies equality of all finite
symbolic coefficients on a common variant-separated support. -/
theorem ground_zeta_injective [AddCancelCommMonoid M] (fresh : FreshSupply Symbol)
    (T : Finset (Term Symbol)) (a b : Term Symbol → M)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, Variant s t → s = t)
    (h : ∀ x, GroundTerm x → zeta T a x = zeta T b x) :
    ∀ s ∈ T, a s = b s :=
  zeta_injective_on T a b hsep (fun s _ => symbolic_zeta_of_ground fresh T a b h s)

/-- The fresh-point argument respects the joint substitution at both
endpoints. Independent freshening of the endpoints is not used. -/
theorem fresh_pair_instance_iff (e : Nat → Symbol)
    (he : ∀ x y, e x = e y → x = y)
    (p q : GroundProbe.Pair Symbol)
    (hp : ∀ x, e x ∉ symbols (pack p))
    (hq : ∀ x, e x ∉ symbols (pack q)) :
    PairInstance (encode e p.1, encode e p.2) q ↔ PairInstance p q := by
  rw [← pack_instance, ← pack_instance]
  change Instance (encode e (pack p)) (pack q) ↔ Instance (pack p) (pack q)
  exact encode_instance_iff e he _ _ hp hq


/-! ## Canonical aggregation of finite indexed families -/

/-- The equivalence used here is mutual substitution instantiation,
not equality of variable names. -/
def variantSetoid (Symbol : Type v) : Setoid (Term Symbol) where
  r := Variant
  iseqv := ⟨fun s => ⟨Instance.refl s,Instance.refl s⟩,
    fun h => ⟨h.2,h.1⟩,
    fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

/-- A choice of representative is useful for finite sums only.
It is noncomputable and imposes no canonical variable naming. -/
noncomputable def representative (s : Term Symbol) : Term Symbol :=
  (Quotient.mk (variantSetoid Symbol) s).out

theorem representative_variant (s : Term Symbol) : Variant (representative s) s :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (variantSetoid Symbol) s))

theorem representative_eq_iff (s t : Term Symbol) :
    representative s = representative t ↔ Variant s t := by
  constructor
  · intro h
    have hs := representative_variant s
    have ht := representative_variant t
    rw [h] at hs
    exact ⟨hs.2.trans ht.1,ht.2.trans hs.1⟩
  · intro h
    have he : Quotient.mk (variantSetoid Symbol) s =
        Quotient.mk (variantSetoid Symbol) t := Quotient.sound h
    exact congrArg Quotient.out he

theorem representative_idem (s : Term Symbol) :
    representative (representative s) = representative s :=
  (representative_eq_iff _ _).mpr (representative_variant s)

section Indexed
universe u
variable {I J : Type u} [Fintype I] [Fintype J]

/-- Each source index is counted once even when two indices name
the same pattern or variants of that pattern. -/
noncomputable def indexedZeta [AddCommMonoid M] (P : I → Term Symbol) (a : I → M)
    (s : Term Symbol) : M := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => Instance s (P i)), a i

noncomputable def classWeight [AddCommMonoid M] (P : I → Term Symbol) (a : I → M)
    (s : Term Symbol) : M := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => Variant (P i) s), a i

noncomputable def aggregate [AddCommMonoid M] (P : I → Term Symbol) (a : I → M)
    (s : Term Symbol) : M := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => representative (P i) = s), a i

theorem aggregate_classWeight [AddCommMonoid M] (P : I → Term Symbol) (a : I → M)
    (s : Term Symbol) : aggregate P a (representative s) = classWeight P a s := by
  classical
  unfold aggregate classWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, representative_eq_iff]

theorem zeta_aggregate [AddCommMonoid M] (P : I → Term Symbol) (a : I → M)
    (T : Finset (Term Symbol)) (hT : ∀ i, representative (P i) ∈ T)
    (s : Term Symbol) : zeta T (aggregate P a) s = indexedZeta P a s := by
  classical
  unfold zeta aggregate indexedZeta
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => h.2.trans (representative_variant (P i)).1,
    fun h => ⟨hT i,h.trans (representative_variant (P i)).2⟩⟩

theorem aggregate_eq_zero_of_absent [AddCommMonoid M] (P : I → Term Symbol) (a : I → M)
    (T : Finset (Term Symbol)) (hT : ∀ i, representative (P i) ∈ T)
    (s : Term Symbol) (hs : s ∉ T) : aggregate P a s = 0 := by
  classical
  unfold aggregate
  apply Finset.sum_eq_zero
  intro i hi
  exact False.elim (hs ((Finset.mem_filter.mp hi).2 ▸ hT i))

/-- Two arbitrary finite indexed programmes have the same ground
weight function only if every mutual-instantiation class has the
same total coefficient. No matching of source indices is assumed. -/
theorem indexed_ground_injective [AddCancelCommMonoid M] (fresh : FreshSupply Symbol)
    (P : I → Term Symbol) (Q : J → Term Symbol) (a : I → M) (b : J → M)
    (h : ∀ x, GroundTerm x → indexedZeta P a x = indexedZeta Q b x) :
    ∀ s, classWeight P a s = classWeight Q b s := by
  classical
  let T := (Finset.univ.image (fun i => representative (P i))) ∪
    (Finset.univ.image (fun j => representative (Q j)))
  have hP : ∀ i, representative (P i) ∈ T := by
    intro i
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hQ : ∀ j, representative (Q j) ∈ T := by
    intro j
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  have hfix : ∀ s ∈ T, representative s = s := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact representative_idem _
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
      exact representative_idem _
  have hsep : ∀ s ∈ T, ∀ t ∈ T, Variant s t → s = t := by
    intro s hs t ht hv
    rw [← hfix s hs,← hfix t ht]
    exact (representative_eq_iff _ _).mpr hv
  have he : ∀ s ∈ T, aggregate P a s = aggregate Q b s := by
    apply ground_zeta_injective fresh T _ _ hsep
    intro x hx
    rw [zeta_aggregate P a T hP,zeta_aggregate Q b T hQ]
    exact h x hx
  intro s
  rw [← aggregate_classWeight,← aggregate_classWeight]
  by_cases hs : representative s ∈ T
  · exact he _ hs
  · rw [aggregate_eq_zero_of_absent P a T hP _ hs,
      aggregate_eq_zero_of_absent Q b T hQ _ hs]

/-- The converse needs no fresh supply: variant classes have the
same matching predicates and their aggregated coefficients suffice. -/
theorem indexed_ground_of_classWeight [AddCommMonoid M]
    (P : I → Term Symbol) (Q : J → Term Symbol) (a : I → M) (b : J → M)
    (h : ∀ s, classWeight P a s = classWeight Q b s) :
    ∀ s, indexedZeta P a s = indexedZeta Q b s := by
  classical
  let T := (Finset.univ.image (fun i => representative (P i))) ∪
    (Finset.univ.image (fun j => representative (Q j)))
  have hP : ∀ i, representative (P i) ∈ T := by
    intro i
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hQ : ∀ j, representative (Q j) ∈ T := by
    intro j
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  have hfix : ∀ s ∈ T, representative s = s := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact representative_idem _
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
      exact representative_idem _
  intro s
  rw [← zeta_aggregate P a T hP,← zeta_aggregate Q b T hQ]
  unfold zeta
  apply Finset.sum_congr rfl
  intro t ht
  have htT := (Finset.mem_filter.mp ht).1
  rw [← hfix t htT,aggregate_classWeight,aggregate_classWeight]
  exact h t

end Indexed


/-! ## From actual reverse probes to finite symbolic coefficients -/

section PairWeights
universe u
variable {I J : Type u} [Fintype I] [Fintype J]

theorem indexedZeta_pair [AddCommMonoid M] (P : I → GroundProbe.Pair Symbol) (a : I → M)
    (s t : Term Symbol) [Fintype (TranscendentalSyntax.QuantitativeCycle.Matching P s t)] :
    indexedZeta (fun i => pack (P i)) a (.pair s t) =
      ∑ i : TranscendentalSyntax.QuantitativeCycle.Matching P s t, a i.val := by
  classical
  unfold indexedZeta
  apply Finset.sum_subtype
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact pack_instance (s,t) (P i)

theorem indexedZeta_nonpair [AddCommMonoid M] (P : I → GroundProbe.Pair Symbol) (a : I → M)
    (x : Term Symbol) (hx : ∀ s t, x ≠ .pair s t) :
    indexedZeta (fun i => pack (P i)) a x = 0 := by
  classical
  unfold indexedZeta
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨ρ,hρ⟩ := (Finset.mem_filter.mp hi).2
  exact False.elim (hx ((P i).1.subst ρ) ((P i).2.subst ρ) hρ.symm)

/-- Finite source coefficients can be read as NNReal. The actual
reverse-probe scalar observations use their ENNReal embeddings. -/
theorem finite_probe_classWeight [DecidableEq Symbol]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0) (v : J → ℝ≥0)
    (h : ∀ s t, GroundTerm s → GroundTerm t → ∀ q : ℚ, 0 < q →
      (weightedExecution
        (EnrichedObject.embed (QuantitativeCycle.ProbeProgramme a b P s t))
        (fun i => i.elim (ENNReal.ofReal (q : ℝ)) (fun j => (w j : ℝ≥0∞)))
        (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) [] < ∞ ↔
       weightedExecution
        (EnrichedObject.embed (QuantitativeCycle.ProbeProgramme a b Q s t))
        (fun i => i.elim (ENNReal.ofReal (q : ℝ)) (fun j => (v j : ℝ≥0∞)))
        (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) [] < ∞)) :
    ∀ p : GroundProbe.Pair Symbol,
      classWeight (fun i => pack (P i)) w (pack p) =
        classWeight (fun j => pack (Q j)) v (pack p) := by
  classical
  have he := indexed_ground_injective fresh (fun i => pack (P i))
    (fun j => pack (Q j)) w v
  apply fun p => he (fun x hx => ?_) (pack p)
  cases x with
  | var n =>
    rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
      indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
  | symbol z =>
    rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
      indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
  | pair s t =>
    have hg := (pack_ground s t).mp hx
    let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching P s t) :=
      Fintype.ofFinite _
    let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching Q s t) :=
      Fintype.ofFinite _
    rw [indexedZeta_pair P w s t,indexedZeta_pair Q v s t]
    have hsum := QuantitativeCycle.weightedExecution_rational_tomography
      hne hg.1 hg.2 (fun i => (w i : ℝ≥0∞)) (fun j => (v j : ℝ≥0∞))
      (h s t hg.1 hg.2)
    rw [← ENNReal.ofNNReal_finsetSum,← ENNReal.ofNNReal_finsetSum] at hsum
    exact ENNReal.coe_inj.mp hsum

end PairWeights


/-! ## Extended-real coefficients: the infinity mask -/

/-- A pattern is masked when an infinite-weight supersumer covers it. -/
def Masked (T : Finset (Term Symbol)) (a : Term Symbol → ℝ≥0∞)
    (s : Term Symbol) : Prop :=
  ∃ t ∈ T, Instance s t ∧ a t = ∞

theorem masked_of_instance {T : Finset (Term Symbol)} {a : Term Symbol → ℝ≥0∞}
    {s t : Term Symbol} (h : Instance s t) (ht : Masked T a t) : Masked T a s := by
  obtain ⟨u,hu,htu,ha⟩ := ht
  exact ⟨u,hu,h.trans htu,ha⟩

theorem zeta_ne_top_iff (T : Finset (Term Symbol)) (a : Term Symbol → ℝ≥0∞)
    (s : Term Symbol) : zeta T a s ≠ ∞ ↔ ¬ Masked T a s := by
  classical
  unfold zeta
  rw [ENNReal.sum_ne_top]
  constructor
  · intro h ⟨t,ht,hst,ha⟩
    exact h t (Finset.mem_filter.mpr ⟨ht,hst⟩) ha
  · intro h t ht ha
    obtain ⟨htT,hst⟩ := Finset.mem_filter.mp ht
    exact h ⟨t,htT,hst,ha⟩

theorem zeta_eq_top_iff (T : Finset (Term Symbol)) (a : Term Symbol → ℝ≥0∞)
    (s : Term Symbol) : zeta T a s = ∞ ↔ Masked T a s := by
  classical
  constructor
  · intro h
    by_contra hm
    exact ((zeta_ne_top_iff T a s).mpr hm) h
  · intro h
    by_contra hz
    exact ((zeta_ne_top_iff T a s).mp hz) h

/-- Unmasked patterns form an upward-closed part of the finite
subsumption order; zeta inversion can be performed there in NNReal. -/
theorem unmasked_coefficients (T : Finset (Term Symbol)) (a b : Term Symbol → ℝ≥0∞)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, Variant s t → s = t)
    (h : ∀ s, zeta T a s = zeta T b s) :
    ∀ s ∈ T, ¬ Masked T a s → a s = b s := by
  classical
  have hm (s : Term Symbol) : Masked T a s ↔ Masked T b s := by
    rw [← zeta_eq_top_iff,← zeta_eq_top_iff,h s]
  let U := T.filter (fun s => ¬ Masked T a s)
  have hu (s : Term Symbol) (hs : s ∈ U) :
      T.filter (fun t => Instance s t) = U.filter (fun t => Instance s t) := by
    ext t
    simp only [U,Finset.mem_filter]
    exact ⟨fun ⟨ht,hst⟩ =>
      ⟨⟨ht,fun ht' => (Finset.mem_filter.mp hs).2 (masked_of_instance hst ht')⟩,hst⟩,
      fun ⟨⟨ht,_⟩,hst⟩ => ⟨ht,hst⟩⟩
  have ha (s : Term Symbol) (hs : s ∈ U) : a s ≠ ∞ := by
    obtain ⟨hsT,hsM⟩ := Finset.mem_filter.mp hs
    exact fun he => hsM ⟨s,hsT,Instance.refl s,he⟩
  have hb (s : Term Symbol) (hs : s ∈ U) : b s ≠ ∞ := by
    obtain ⟨hsT,hsM⟩ := Finset.mem_filter.mp hs
    exact fun he => hsM ((hm s).mpr ⟨s,hsT,Instance.refl s,he⟩)
  have hz (s : Term Symbol) (hs : s ∈ U) :
      zeta U (fun t => (a t).toNNReal) s = zeta U (fun t => (b t).toNNReal) s := by
    have he := congrArg ENNReal.toNNReal (h s)
    unfold zeta at he ⊢
    rw [hu s hs,
      ENNReal.toNNReal_sum (fun t ht => ha t (Finset.mem_filter.mp ht).1),
      ENNReal.toNNReal_sum (fun t ht => hb t (Finset.mem_filter.mp ht).1)] at he
    exact he
  have hf := zeta_injective_on U (fun t => (a t).toNNReal) (fun t => (b t).toNNReal)
    (fun s hs t ht => hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1) hz
  intro s hs hmask
  have hsU : s ∈ U := Finset.mem_filter.mpr ⟨hs,hmask⟩
  have he := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (hf s hsU)
  rw [ENNReal.coe_toNNReal (ha s hsU),ENNReal.coe_toNNReal (hb s hsU)] at he
  exact he

/-- Exact observable data: the entire downward infinity mask, and
the coefficients on its complement. This does not cancel infinity. -/
theorem extended_zeta_iff (fresh : FreshSupply Symbol)
    (T : Finset (Term Symbol)) (a b : Term Symbol → ℝ≥0∞)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, Variant s t → s = t) :
    (∀ s, GroundTerm s → zeta T a s = zeta T b s) ↔
      (∀ s, Masked T a s ↔ Masked T b s) ∧
      (∀ s ∈ T, ¬ Masked T a s → a s = b s) := by
  classical
  constructor
  · intro h
    have hz := symbolic_zeta_of_ground fresh T a b h
    refine ⟨fun s => ?_,unmasked_coefficients T a b hsep hz⟩
    rw [← zeta_eq_top_iff,← zeta_eq_top_iff,hz s]
  · rintro ⟨hm,hc⟩ s _
    by_cases hs : Masked T a s
    · rw [(zeta_eq_top_iff T a s).mpr hs,
        (zeta_eq_top_iff T b s).mpr ((hm s).mp hs)]
    · unfold zeta
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨htT,hst⟩ := Finset.mem_filter.mp ht
      exact hc t htT (fun hmt => hs (masked_of_instance hst hmt))


/-! ## Canonical normal form on a common finite support -/

def StrictMasked (T : Finset (Term Symbol)) (a : Term Symbol → ℝ≥0∞)
    (s : Term Symbol) : Prop :=
  ∃ t ∈ T, Instance s t ∧ ¬ Instance t s ∧ a t = ∞

theorem strictMasked_iff (T : Finset (Term Symbol)) (a : Term Symbol → ℝ≥0∞)
    (s : Term Symbol) :
    StrictMasked T a s ↔ ∃ t ∈ T, Instance s t ∧ ¬ Instance t s ∧ Masked T a t := by
  constructor
  · rintro ⟨t,ht,hst,hts,ha⟩
    exact ⟨t,ht,hst,hts,t,ht,Instance.refl t,ha⟩
  · rintro ⟨t,_,hst,hts,u,hu,htu,ha⟩
    exact ⟨u,hu,hst.trans htu,fun hus => hts (htu.trans hus),ha⟩

theorem strictMasked_congr (T : Finset (Term Symbol)) (a b : Term Symbol → ℝ≥0∞)
    (h : ∀ s, Masked T a s ↔ Masked T b s) (s : Term Symbol) :
    StrictMasked T a s ↔ StrictMasked T b s := by
  rw [strictMasked_iff,strictMasked_iff]
  constructor
  · rintro ⟨t,ht,hst,hts,hm⟩
    exact ⟨t,ht,hst,hts,(h t).mp hm⟩
  · rintro ⟨t,ht,hst,hts,hm⟩
    exact ⟨t,ht,hst,hts,(h t).mpr hm⟩

noncomputable def normalWeight (T : Finset (Term Symbol))
    (a : Term Symbol → ℝ≥0∞) (s : Term Symbol) : ℝ≥0∞ := by
  classical
  exact if StrictMasked T a s then 0 else a s

theorem normalWeight_of_unmasked (T : Finset (Term Symbol))
    (a : Term Symbol → ℝ≥0∞) (s : Term Symbol) (h : ¬ Masked T a s) :
    normalWeight T a s = a s := by
  classical
  unfold normalWeight
  apply ite_eq_right
  rintro ⟨t,ht,hst,_,ha⟩
  exact h ⟨t,ht,hst,ha⟩

theorem normal_mask (T : Finset (Term Symbol)) (a : Term Symbol → ℝ≥0∞)
    (s : Term Symbol) : Masked T (normalWeight T a) s ↔ Masked T a s := by
  classical
  constructor
  · rintro ⟨t,ht,hst,hn⟩
    unfold normalWeight at hn
    by_cases hm : StrictMasked T a t
    · rw [ite_eq_left hm] at hn
      exact False.elim (ENNReal.zero_ne_top hn)
    · rw [ite_eq_right hm] at hn
      exact ⟨t,ht,hst,hn⟩
  · rintro ⟨t,ht,hst,ha⟩
    let L := (T.filter (fun t => a t = ∞)).toList
    have htL : t ∈ L := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨ht,ha⟩)
    obtain ⟨u,hu,htu⟩ := maximal_above L t htL
    obtain ⟨huT,huA⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hu.1)
    have hn : ¬ StrictMasked T a u := by
      rintro ⟨v,hv,huv,hvu,hva⟩
      exact hvu (hu.2 v (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hv,hva⟩)) huv)
    refine ⟨u,huT,hst.trans htu,?_⟩
    unfold normalWeight
    rw [ite_eq_right hn,huA]

/-- Deleting all strictly masked coefficients preserves every symbolic
zeta sum, not just ground observations. -/
theorem normal_zeta (T : Finset (Term Symbol)) (a : Term Symbol → ℝ≥0∞)
    (s : Term Symbol) : zeta T (normalWeight T a) s = zeta T a s := by
  classical
  by_cases hm : Masked T a s
  · rw [(zeta_eq_top_iff T a s).mpr hm,
      (zeta_eq_top_iff T (normalWeight T a) s).mpr ((normal_mask T a s).mpr hm)]
  · unfold zeta
    apply Finset.sum_congr rfl
    intro t ht
    exact normalWeight_of_unmasked T a t
      (fun h => hm (masked_of_instance (Finset.mem_filter.mp ht).2 h))

theorem normalWeight_idem (T : Finset (Term Symbol)) (a : Term Symbol → ℝ≥0∞)
    (s : Term Symbol) : normalWeight T (normalWeight T a) s = normalWeight T a s := by
  classical
  have he := strictMasked_congr T (normalWeight T a) a (normal_mask T a) s
  change (if StrictMasked T (normalWeight T a) s then 0 else normalWeight T a s) =
    normalWeight T a s
  by_cases hs : StrictMasked T a s
  · rw [ite_eq_left (he.mpr hs)]
    exact (ite_eq_left hs : (if StrictMasked T a s then 0 else a s) = 0).symm
  · rw [ite_eq_right (fun h => hs (he.mp h))]

/-- Equality of ground functions is exactly equality of normal
coefficients on the common support. Zero entries may be omitted. -/
theorem normal_zeta_iff (fresh : FreshSupply Symbol)
    (T : Finset (Term Symbol)) (a b : Term Symbol → ℝ≥0∞)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, Variant s t → s = t) :
    (∀ s, GroundTerm s → zeta T a s = zeta T b s) ↔
      (∀ s ∈ T, normalWeight T a s = normalWeight T b s) := by
  classical
  constructor
  · intro h
    obtain ⟨hm,hc⟩ := (extended_zeta_iff fresh T a b hsep).mp h
    intro s hs
    have he := strictMasked_congr T a b hm s
    by_cases hstrict : StrictMasked T a s
    · unfold normalWeight
      rw [ite_eq_left hstrict,ite_eq_left (he.mp hstrict)]
    · by_cases hmask : Masked T a s
      · have ha : a s = ∞ := by
          obtain ⟨t,ht,hst,hat⟩ := hmask
          have hts : Instance t s := by
            by_contra hn
            exact hstrict ⟨t,ht,hst,hn,hat⟩
          rwa [hsep s hs t ht ⟨hst,hts⟩]
        have hb : b s = ∞ := by
          obtain ⟨t,ht,hst,hbt⟩ := (hm s).mp hmask
          have hts : Instance t s := by
            by_contra hn
            exact hstrict (he.mpr ⟨t,ht,hst,hn,hbt⟩)
          rwa [hsep s hs t ht ⟨hst,hts⟩]
        unfold normalWeight
        rw [ite_eq_right hstrict,ite_eq_right (fun h => hstrict (he.mpr h)),ha,hb]
      · rw [normalWeight_of_unmasked T a s hmask,
          normalWeight_of_unmasked T b s (fun h => hmask ((hm s).mpr h))]
        exact hc s hs hmask
  · intro h s _
    rw [← normal_zeta T a s,← normal_zeta T b s]
    unfold zeta
    exact Finset.sum_congr rfl (fun t ht => h t (Finset.mem_filter.mp ht).1)


/-! ## Presentation-independent normal form of finite indexed families -/

section IndexedNormal
universe u u'
variable {I : Type u} {J : Type u'} [Fintype I] [Fintype J]

noncomputable def representativeSupport (P : I → Term Symbol) : Finset (Term Symbol) := by
  classical
  exact Finset.univ.image (fun i => representative (P i))

theorem mem_representativeSupport (P : I → Term Symbol) (i : I) :
    representative (P i) ∈ representativeSupport P := by
  classical
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem representativeSupport_fixed (P : I → Term Symbol)
    (s : Term Symbol) (hs : s ∈ representativeSupport P) : representative s = s := by
  classical
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  exact representative_idem _

/-- The coefficient function of the normal form, on all variant
classes. Its support is finite; omitted coefficients are zero. -/
noncomputable def indexedNormal (P : I → Term Symbol) (a : I → ℝ≥0∞)
    (s : Term Symbol) : ℝ≥0∞ :=
  normalWeight (representativeSupport P) (aggregate P a) (representative s)

theorem indexedNormal_variant (P : I → Term Symbol) (a : I → ℝ≥0∞)
    {s t : Term Symbol} (h : Variant s t) :
    indexedNormal P a s = indexedNormal P a t := by
  unfold indexedNormal
  rw [(representative_eq_iff s t).mpr h]

theorem indexedNormal_on_extension (P : I → Term Symbol) (a : I → ℝ≥0∞)
    (T : Finset (Term Symbol)) (hT : representativeSupport P ⊆ T)
    (s : Term Symbol) :
    indexedNormal P a s = normalWeight T (aggregate P a) (representative s) := by
  classical
  have he : StrictMasked (representativeSupport P) (aggregate P a) (representative s) ↔
      StrictMasked T (aggregate P a) (representative s) := by
    constructor
    · rintro ⟨t,ht,hst,hts,ha⟩
      exact ⟨t,hT ht,hst,hts,ha⟩
    · rintro ⟨t,_,hst,hts,ha⟩
      have ht : t ∈ representativeSupport P := by
        by_contra hn
        have hz := aggregate_eq_zero_of_absent P a (representativeSupport P)
          (mem_representativeSupport P) t hn
        exact ENNReal.zero_ne_top (hz.symm.trans ha)
      exact ⟨t,ht,hst,hts,ha⟩
  unfold indexedNormal normalWeight
  rw [he]

theorem indexedNormal_absent (P : I → Term Symbol) (a : I → ℝ≥0∞)
    (s : Term Symbol) (hs : representative s ∉ representativeSupport P) :
    indexedNormal P a s = 0 := by
  classical
  have hz := aggregate_eq_zero_of_absent P a (representativeSupport P)
    (mem_representativeSupport P) _ hs
  unfold indexedNormal normalWeight
  rw [hz]
  split <;> rfl

/-- Two finite indexed extended-real pattern families have identical
ground weights exactly when their canonical normal coefficients
agree on every variant class. No common source support is assumed. -/
theorem indexed_normal_iff (fresh : FreshSupply Symbol)
    (P : I → Term Symbol) (Q : J → Term Symbol) (a : I → ℝ≥0∞) (b : J → ℝ≥0∞) :
    (∀ x, GroundTerm x → indexedZeta P a x = indexedZeta Q b x) ↔
      (∀ s, indexedNormal P a s = indexedNormal Q b s) := by
  classical
  let T := representativeSupport P ∪ representativeSupport Q
  have hPT : representativeSupport P ⊆ T := Finset.subset_union_left
  have hQT : representativeSupport Q ⊆ T := Finset.subset_union_right
  have hfix : ∀ s ∈ T, representative s = s := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact representativeSupport_fixed P s hs
    · exact representativeSupport_fixed Q s hs
  have hsep : ∀ s ∈ T, ∀ t ∈ T, Variant s t → s = t := by
    intro s hs t ht hv
    rw [← hfix s hs,← hfix t ht]
    exact (representative_eq_iff _ _).mpr hv
  have hzP := zeta_aggregate P a T (fun i => hPT (mem_representativeSupport P i))
  have hzQ := zeta_aggregate Q b T (fun j => hQT (mem_representativeSupport Q j))
  constructor
  · intro h
    have hz : ∀ x, GroundTerm x → zeta T (aggregate P a) x = zeta T (aggregate Q b) x := by
      intro x hx
      rw [hzP,hzQ]
      exact h x hx
    have hn := (normal_zeta_iff fresh T _ _ hsep).mp hz
    intro s
    by_cases hs : representative s ∈ T
    · rw [indexedNormal_on_extension P a T hPT,indexedNormal_on_extension Q b T hQT]
      exact hn _ hs
    · rw [indexedNormal_absent P a s (fun hp => hs (hPT hp)),
        indexedNormal_absent Q b s (fun hq => hs (hQT hq))]
  · intro h x hx
    rw [← hzP,← hzQ]
    apply (normal_zeta_iff fresh T _ _ hsep).mpr _ x hx
    intro s hs
    have he := h s
    rw [indexedNormal_on_extension P a T hPT,
      indexedNormal_on_extension Q b T hQT,hfix s hs] at he
    exact he

end IndexedNormal


/-! ## Actual extended-real probe classification with finite offsets -/

section OffsetNormal
universe u
variable {I J K L : Type u} [Fintype I] [Fintype J]

/-- Finiteness of the genuine weighted execution coefficient against
a rational reverse ground probe, including a family of source scalars. -/
def OffsetProbeFinite [DecidableEq Symbol] {I K : Type u}
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (c : K → ℝ≥0∞)
    (s t : Term Symbol) (q : ℚ) : Prop :=
  weightedExecution
    (EnrichedObject.embed (Sum.elim (QuantitativeCycle.ProbeProgramme a b P s t)
      (QuantitativeCycle.EmptyProgramme K Symbol)))
    (Sum.elim (fun i => i.elim (ENNReal.ofReal (q : ℝ)) w) c)
    (fun z => TranscendentalSyntax.QuantitativeCycle.probeSelection a b z ∨ False) [] < ∞

/-- With finite total source scalars and arbitrary finite indexed
extended-real forward weights, all rational reverse ground probes
agree on finiteness iff the weighted symbolic normal forms agree.
This is a restricted test characterization, not yet adequacy for
all dual-interface contexts. -/
theorem offset_probe_normal_iff [DecidableEq Symbol]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (c : K → ℝ≥0∞) (d : L → ℝ≥0∞)
    (hc : (∑' k, c k) < ∞) (hd : (∑' l, d l) < ∞) :
    (∀ s t, GroundTerm s → GroundTerm t → ∀ q : ℚ, 0 < q →
      (OffsetProbeFinite a b P w c s t q ↔ OffsetProbeFinite a b Q v d s t q)) ↔
    (∀ p, indexedNormal (fun i => pack (P i)) w p =
      indexedNormal (fun j => pack (Q j)) v p) := by
  classical
  rw [← indexed_normal_iff fresh]
  constructor
  · intro h x hx
    cases x with
    | var n =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | symbol z =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | pair s t =>
      have hg := (pack_ground s t).mp hx
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching P s t) :=
        Fintype.ofFinite _
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching Q s t) :=
        Fintype.ofFinite _
      rw [indexedZeta_pair P w s t,indexedZeta_pair Q v s t]
      exact QuantitativeCycle.weightedExecution_offset_tomography
        hne hg.1 hg.2 w v c d hc hd (h s t hg.1 hg.2)
  · intro h s t hs ht q _
    let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching P s t) :=
      Fintype.ofFinite _
    let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching Q s t) :=
      Fintype.ofFinite _
    have he := h (.pair s t) ((pack_ground s t).mpr ⟨hs,ht⟩)
    rw [indexedZeta_pair P w s t,indexedZeta_pair Q v s t] at he
    unfold OffsetProbeFinite
    rw [QuantitativeCycle.weightedExecution_probe_offset_finite_iff hne hs ht w _ c hc,
      QuantitativeCycle.weightedExecution_probe_offset_finite_iff hne hs ht v _ d hd,he]

end OffsetNormal


/-! ## Summation gate for contextual masking

To establish actual contextual adequacy it is enough to construct,
for every changed positive scalar contribution, an infinite
contribution of the retained programme. The following lemma isolates
the analytic step on the genuine execution fibre. It does not assert
that the required replacement of interactions has been constructed.
-/

theorem tsum_eq_of_masked_differences {K : Type*} (f g : K → ℝ≥0∞)
    (hle : ∀ k, g k ≤ f k)
    (hmask : ∀ k, f k ≠ g k → ∃ j, g j = ∞) :
    (∑' k, f k) = ∑' k, g k := by
  classical
  by_cases h : ∃ k, f k ≠ g k
  · obtain ⟨k,hk⟩ := h
    obtain ⟨j,hj⟩ := hmask k hk
    have hf : f j = ∞ := top_unique (hj ▸ hle j)
    rw [ENNReal.tsum_eq_top_of_eq_top ⟨j,hf⟩,
      ENNReal.tsum_eq_top_of_eq_top ⟨j,hj⟩]
  · apply tsum_congr
    intro k
    by_contra hk
    exact h ⟨k,hk⟩

/-- On a fixed enriched programme, weight deletion preserves an
actual measured coefficient if every changed contribution has an
infinite retained witness in that same labelled residual fibre. -/
theorem weightedExecution_eq_of_masked_differences {I : Type*}
    [DecidableEq Symbol] (X : EnrichedObject I Symbol)
    (w v : I → ℝ≥0∞) (B : Symbol → Prop) (R : LabelledClause Symbol)
    (hle : ∀ k : {k : EnrichedExecution X B //
      LabelledClause.Variant (EnrichedExecution.residual X B k) R},
      groupoidWeight v (EnrichedExecution.rep X B k.val) ≤
        groupoidWeight w (EnrichedExecution.rep X B k.val))
    (hmask : ∀ k : {k : EnrichedExecution X B //
      LabelledClause.Variant (EnrichedExecution.residual X B k) R},
      groupoidWeight w (EnrichedExecution.rep X B k.val) ≠
        groupoidWeight v (EnrichedExecution.rep X B k.val) →
      ∃ j : {j : EnrichedExecution X B //
        LabelledClause.Variant (EnrichedExecution.residual X B j) R},
        groupoidWeight v (EnrichedExecution.rep X B j.val) = ∞) :
    weightedExecution X w B R = weightedExecution X v B R := by
  unfold weightedExecution
  exact tsum_eq_of_masked_differences _ _ hle hmask


/-! ## Position-preserving replacement of scalar interactions -/

section ScalarReplacement
universe u u'
variable {I : Type u} {J : Type u'}
variable {P : I → Clause Symbol} {Q : J → Clause Symbol}
variable {δ : Interaction I} {γ : Interaction J}

/-- Substitution cannot remove an occurrence. In particular an empty
resolvent means every item is linked, independently of the unifier. -/
theorem resolvent_nil_iff_all_linked [DecidableEq Symbol] :
    δ.resolvent P = [] ↔ ∀ o ∈ δ.occurrences P, o ∈ δ.endpoints := by
  constructor
  · intro h o ho
    by_contra hn
    obtain ⟨x,hx⟩ := Interaction.mem_occurrences_iff.mp ho
    have hu := Interaction.mem_unlinked.mpr ⟨ho,hn⟩
    have hm : ∃ y, y ∈ δ.resolvent P := by
      unfold Interaction.resolvent Interaction.resolventWith
      refine ⟨(x.rename (slot o.inst)).subst ((δ.unifier P).getD Term.var),?_⟩
      exact List.mem_filterMap.mpr ⟨o,hu,by rw [hx]; rfl⟩
    rw [h] at hm
    simp at hm
  · intro h
    have hu : δ.unlinked P = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro o ho
      obtain ⟨ho,hn⟩ := Interaction.mem_unlinked.mp ho
      exact hn (h o ho)
    simp [Interaction.resolvent,Interaction.resolventWith,hu]

/-- The new and old occurrence data have a common local instance.
This is an ordered condition: it does not identify the two ports of
a flow or allow permutations of the positions of a test clause. -/
def LocalAgreement (δ : Interaction I) (P : I → Clause Symbol)
    (γ : Interaction J) (Q : J → Clause Symbol)
    (ρ τ : Nat → Term Symbol) : Prop :=
  ∀ o, (δ.item P o).map (Item.subst (fun x => ρ (slot o.inst x))) =
    (γ.item Q o).map (Item.subst (fun x => τ (slot o.inst x)))

theorem LocalAgreement.literal_transfer {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) {o : Occurrence} {a : Literal Symbol}
    (ha : δ.literal P o = some a) :
    ∃ b, γ.literal Q o = some b ∧
      a.subst (fun x => ρ (slot o.inst x)) = b.subst (fun x => τ (slot o.inst x)) := by
  have hi := Interaction.literal_eq_some.mp ha
  have he := h o
  rw [hi] at he
  cases hj : γ.item Q o with
  | none => simp [hj] at he
  | some y =>
    cases y with
    | term t => simp [hj,Item.subst] at he
    | literal b =>
      refine ⟨b,Interaction.literal_eq_some.mpr hj,?_⟩
      exact Item.literal.inj (Option.some.inj (by simpa only [hj,Option.map_some,Item.subst] using he))

theorem LocalAgreement.symm {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) : LocalAgreement γ Q δ P τ ρ :=
  fun o => (h o).symm

theorem LocalAgreement.occurrences_iff {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) (o : Occurrence) :
    o ∈ δ.occurrences P ↔ o ∈ γ.occurrences Q := by
  rw [Interaction.mem_occurrences_iff,Interaction.mem_occurrences_iff]
  have he := h o
  cases hd : δ.item P o <;> cases hg : γ.item Q o <;> simp_all

/-- If the old interaction is solvable, agreement of instantiated
items transfers the equation witness to the new interaction, with
the same links. This is independent of completion and weights. -/
theorem LocalAgreement.solves {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) (hl : γ.links = δ.links)
    (hs : FiniteUnification.Solves (δ.equations P) ρ) :
    FiniteUnification.Solves (γ.equations Q) τ := by
  intro e he
  obtain ⟨l,hl',h₁,h₂⟩ := Interaction.mem_equations.mp he
  obtain ⟨a,ha,ea⟩ := Interaction.argument_eq_some.mp h₁
  obtain ⟨b,hb,eb⟩ := Interaction.argument_eq_some.mp h₂
  obtain ⟨a',ha',hA⟩ := h.symm.literal_transfer ha
  obtain ⟨b',hb',hB⟩ := h.symm.literal_transfer hb
  have hd := hs _ (Interaction.mem_equations_of_mem_links (δ := δ)
    (hl ▸ hl') (Interaction.argument_eq_some.mpr ⟨a',ha',rfl⟩)
    (Interaction.argument_eq_some.mpr ⟨b',hb',rfl⟩))
  change (a'.arg.rename (slot l.1.inst)).subst ρ =
    (b'.arg.rename (slot l.2.inst)).subst ρ at hd
  change e.1.subst τ = e.2.subst τ
  rw [← ea,← eb,Term.subst_rename,Term.subst_rename]
  rw [Term.subst_rename,Term.subst_rename] at hd
  exact (congrArg Literal.arg hA).trans (hd.trans (congrArg Literal.arg hB).symm)

theorem reaches_of_same_links (hl : γ.links = δ.links) {n m : Nat}
    (h : δ.Reaches n m) : γ.Reaches n m := by
  induction h with
  | refl => exact .refl _
  | tail _ he ih =>
    apply Interaction.Reaches.tail ih
    obtain ⟨l,hm,he⟩ := he
    exact ⟨l,hl.symm ▸ hm,he⟩

/-- Transfer admissibility on the same graph. The old solution and
the common local instances certify the new complementarity. -/
theorem LocalAgreement.admissible {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) (hl : γ.links = δ.links)
    (hn : γ.instances.length = δ.instances.length)
    (hs : FiniteUnification.Solves (δ.equations P) ρ)
    {A : Symbol → Prop} (ha : δ.Admissible P A) : γ.Admissible Q A := by
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    have hz := congrArg List.length he
    rw [hn] at hz
    exact ha.nonempty (List.length_eq_zero_iff.mp hz)
  · intro l hm
    have hm' : l ∈ δ.links := hl ▸ hm
    obtain ⟨a,b,ha',hb',hA,hc⟩ := ha.complementary l hm'
    obtain ⟨a',h₁,e₁⟩ := h.literal_transfer ha'
    obtain ⟨b',h₂,e₂⟩ := h.literal_transfer hb'
    have eA : a.symbol = a'.symbol := by
      simpa only [Literal.subst_symbol] using congrArg Literal.symbol e₁
    have eB : b.symbol = b'.symbol := by
      simpa only [Literal.subst_symbol] using congrArg Literal.symbol e₂
    have eS : a.sign = a'.sign := by
      simpa only [Literal.subst_sign] using congrArg Literal.sign e₁
    have eT : b.sign = b'.sign := by
      simpa only [Literal.subst_sign] using congrArg Literal.sign e₂
    have hd := hs _ (Interaction.mem_equations_of_mem_links (δ := δ) hm'
      (Interaction.argument_eq_some.mpr ⟨a,ha',rfl⟩)
      (Interaction.argument_eq_some.mpr ⟨b,hb',rfl⟩))
    change (a.arg.rename (slot l.1.inst)).subst ρ =
      (b.arg.rename (slot l.2.inst)).subst ρ at hd
    rw [Term.subst_rename,Term.subst_rename] at hd
    exact ⟨a',b',h₁,h₂,eA ▸ hA,
      fun he => hc.1 (eS.trans (he.trans eT.symm)),
      eA.symm.trans (hc.2.1.trans eB),
      fun x => τ (slot l.1.inst x),fun x => τ (slot l.2.inst x),
      (congrArg Literal.arg e₁).symm.trans (hd.trans (congrArg Literal.arg e₂))⟩
  · simpa only [Interaction.endpoints,hl] using ha.disjoint
  · intro n hlt
    exact reaches_of_same_links hl (ha.connected n (hn ▸ hlt))

/-- Local replacement of an accepted empty-residual interaction
preserves actual maximal acceptance and its empty residual. The
new programme may have arbitrary arity and arbitrary source indices.
The hypothesis concerns only the particular finite interaction. -/
theorem LocalAgreement.accepted_scalar [DecidableEq Symbol]
    {ρ τ : Nat → Term Symbol} (h : LocalAgreement δ P γ Q ρ τ)
    (hl : γ.links = δ.links) (hn : γ.instances.length = δ.instances.length)
    (hs : FiniteUnification.Solves (δ.equations P) ρ)
    {A : Symbol → Prop} (ha : (EnrichedObject.embed P).Accepted A δ)
    (he : (EnrichedObject.embed P).residual δ = []) :
    (EnrichedObject.embed Q).Accepted A γ ∧ (EnrichedObject.embed Q).residual γ = [] := by
  have hP := EnrichedObject.accepted_embed.mp ha
  have hr := EnrichedObject.residual_embed_values (P := P) δ
  rw [he] at hr
  have hnil : δ.resolvent P = [] := by simpa [LabelledClause.values] using hr.symm
  have hall := resolvent_nil_iff_all_linked.mp hnil
  have hall' : ∀ o ∈ γ.occurrences Q, o ∈ γ.endpoints := by
    intro o ho
    simpa only [Interaction.endpoints,hl] using hall o ((h.occurrences_iff o).mpr ho)
  have hacc : γ.Accepted Q A .maximal := by
    refine ⟨h.admissible hl hn hs hP.admissible,⟨τ,h.solves hl hs⟩,?_⟩
    intro o a ho _
    exact hall' o (Interaction.mem_occurrences_of_item_eq_some (Interaction.literal_eq_some.mp ho))
  have hnil' : γ.resolvent Q = [] := resolvent_nil_iff_all_linked.mpr hall'
  have hv := EnrichedObject.residual_embed_values (P := Q) γ
  rw [hnil'] at hv
  refine ⟨EnrichedObject.accepted_embed.mpr hacc,?_⟩
  cases hR : (EnrichedObject.embed Q).residual γ with
  | nil => rfl
  | cons x xs => simp [hR,LabelledClause.values] at hv


/-- Assemble independently chosen local substitutions into a single
slot substitution. Ordered clause subsumption is sufficient for the
local agreement used in scalar replacement. -/
theorem localAgreement_of_ordered_instances
    (ρ : Nat → Term Symbol) (σ : Nat → Nat → Term Symbol)
    (hn : γ.instances.length = δ.instances.length)
    (hcover : ∀ n i j, δ.instances[n]? = some i →
      γ.instances[n]? = some j → (Q j).subst (σ n) = P i) :
    ∃ τ : Nat → Term Symbol, LocalAgreement δ P γ Q ρ τ := by
  let τ : Nat → Term Symbol := fun z =>
    match unslot z with
    | some (n,x) => (σ n x).subst (fun y => ρ (slot n y))
    | none => Term.var z
  have hτ (n x : Nat) : τ (slot n x) =
      (σ n x).subst (fun y => ρ (slot n y)) := by simp [τ]
  refine ⟨τ,?_⟩
  intro o
  unfold Interaction.item
  cases hi : δ.instances[o.inst]? with
  | none =>
    have hlt : δ.instances.length ≤ o.inst := List.getElem?_eq_none_iff.mp hi
    have hj : γ.instances[o.inst]? = none := List.getElem?_eq_none_iff.mpr (hn.symm ▸ hlt)
    rw [hj]
    rfl
  | some i =>
    have hlt : o.inst < γ.instances.length := hn.symm ▸ (List.getElem?_eq_some_iff.mp hi).1
    let j := γ.instances[o.inst]
    have hj : γ.instances[o.inst]? = some j := List.getElem?_eq_getElem hlt
    rw [hj]
    change ((P i)[o.pos]?).map (Item.subst (fun x => ρ (slot o.inst x))) =
      ((Q j)[o.pos]?).map (Item.subst (fun x => τ (slot o.inst x)))
    have he : (P i).subst (fun x => ρ (slot o.inst x)) =
        (Q j).subst (fun x => τ (slot o.inst x)) := by
      rw [← hcover o.inst i j hi hj,Clause.subst_subst]
      congr 1
      exact funext (fun x => (hτ o.inst x).symm)
    have hh := congrArg (fun C : Clause Symbol => C[o.pos]?) he
    simpa only [Clause.subst,List.getElem?_map] using hh

end ScalarReplacement


/-! ## Masked weight deletion in arbitrary scalar contexts -/

section MaskedDeletion
universe u
variable {I : Type u}

private theorem list_weight_mono (w v : I → ℝ≥0∞) (h : ∀ i, v i ≤ w i)
    (L : List I) : (L.map v).prod ≤ (L.map w).prod := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_le_mul' (h i) ih

private theorem list_weight_ne_zero (w : I → ℝ≥0∞) (L : List I) :
    (L.map w).prod ≠ 0 ↔ ∀ i ∈ L, w i ≠ 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [← pos_iff_ne_zero,ENNReal.mul_pos_iff,pos_iff_ne_zero,pos_iff_ne_zero,ih]
    constructor
    · rintro ⟨hi,hL⟩ j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hL j hj
    · intro h
      exact ⟨h i (List.mem_cons_self ..),fun j hj => h j (List.mem_cons_of_mem i hj)⟩

private theorem list_weight_top (w : I → ℝ≥0∞) (L : List I)
    (hn : ∀ i ∈ L, w i ≠ 0) (ht : ∃ i ∈ L, w i = ∞) :
    (L.map w).prod = ∞ := by
  induction L with
  | nil => simp at ht
  | cons i L ih =>
    obtain ⟨j,hj,he⟩ := ht
    simp only [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hj with hji | hj
    · subst j
      rw [he,ENNReal.top_mul ((list_weight_ne_zero w L).mpr
        (fun k hk => hn k (List.mem_cons_of_mem i hk)))]
    · rw [ih (fun k hk => hn k (List.mem_cons_of_mem i hk)) ⟨j,hj,he⟩,
        ENNReal.mul_top (hn i (by simp))]

private theorem list_weight_congr (w v : I → ℝ≥0∞) (L : List I)
    (h : ∀ i ∈ L, w i = v i) : (L.map w).prod = (L.map v).prod := by
  rw [List.map_congr_left h]

/-- A map of source indices with ordered subsumption witnesses
preserves every accepted scalar interaction. It need not be injective. -/
theorem reindex_ordered_scalar [DecidableEq Symbol]
    (P : I → Clause Symbol) (e : I → I)
    (σ : I → Nat → Term Symbol) (hcover : ∀ i, (P (e i)).subst (σ i) = P i)
    (A : Symbol → Prop) (δ : Interaction I)
    (ha : (EnrichedObject.embed P).Accepted A δ)
    (he : (EnrichedObject.embed P).residual δ = []) :
    (EnrichedObject.embed P).Accepted A (δ.reindex e) ∧
      (EnrichedObject.embed P).residual (δ.reindex e) = [] := by
  let γ := δ.reindex e
  obtain ⟨ρ,hρ⟩ := (EnrichedObject.accepted_embed.mp ha).solvable
  let σ' : Nat → Nat → Term Symbol := fun n => (δ.instances[n]?).elim Term.var σ
  have hn : γ.instances.length = δ.instances.length := by simp [γ]
  have hc : ∀ n i j, δ.instances[n]? = some i →
      γ.instances[n]? = some j → (P j).subst (σ' n) = P i := by
    intro n i j hi hj
    have hj' : γ.instances[n]? = some (e i) := by
      simp [γ,Interaction.reindex,List.getElem?_map,hi]
    have heq : j = e i := Option.some.inj (hj.symm.trans hj')
    rw [heq]
    simpa [σ',hi] using hcover i
  obtain ⟨τ,ht⟩ := localAgreement_of_ordered_instances ρ σ' hn hc
  exact ht.accepted_scalar rfl hn hρ ha he

/-- Contextual masking, on the actual empty coefficient, for a
fixed embedded programme. Every changed positive source coefficient
must admit an ordered infinite-weight replacement in the retained
weights. Test clauses can be arbitrary and unchanged; no bound on
the number of source indices or accepted classes is needed. -/
theorem scalar_weightedExecution_masked [DecidableEq Symbol]
    (P : I → Clause Symbol) (w v : I → ℝ≥0∞)
    (hle : ∀ i, v i ≤ w i)
    (hcover : ∀ i, w i ≠ 0 → w i ≠ v i →
      ∃ j, v j = ∞ ∧ ∃ σ : Nat → Term Symbol, (P j).subst σ = P i)
    (A : Symbol → Prop) :
    weightedExecution (EnrichedObject.embed P) w A [] =
      weightedExecution (EnrichedObject.embed P) v A [] := by
  classical
  apply weightedExecution_eq_of_masked_differences
  · intro k
    unfold groupoidWeight interactionWeight
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul' (list_weight_mono w v hle _) le_rfl
  · intro k hk
    let X := EnrichedObject.embed P
    let δ := EnrichedExecution.rep X A k.val
    have ha : X.Accepted A δ := EnrichedExecution.rep_accepted X A k.val
    have he : X.residual δ = [] := by
      obtain ⟨ρ,hρ⟩ := k.property.1
      have hl := hρ.length_eq
      simpa [X,δ,EnrichedExecution.residual,LabelledClause.instantiate] using hl
    have hneq : groupoidWeight w δ ≠ groupoidWeight v δ := hk
    have hpos : interactionWeight w δ ≠ 0 := by
      intro hz
      have hv : interactionWeight v δ = 0 := by
        apply le_antisymm
        · rw [← hz]
          exact list_weight_mono w v hle δ.instances
        · exact zero_le
      apply hneq
      simp [groupoidWeight,hz,hv]
    have hn : ∀ i ∈ δ.instances, w i ≠ 0 :=
      (list_weight_ne_zero w δ.instances).mp hpos
    have hchanged : ∃ i ∈ δ.instances, w i ≠ v i := by
      by_contra h
      apply hneq
      have heq : ∀ i ∈ δ.instances, w i = v i := by
        intro i hi
        by_contra hne
        exact h ⟨i,hi,hne⟩
      unfold groupoidWeight interactionWeight
      rw [list_weight_congr w v δ.instances heq]
    let H (i : I) : Prop := w i ≠ 0 ∧ w i ≠ v i
    let e (i : I) : I := if h : H i then Classical.choose (hcover i h.1 h.2) else i
    have eh (i : I) (h : H i) : v (e i) = ∞ ∧
        ∃ σ : Nat → Term Symbol, (P (e i)).subst σ = P i := by
      unfold e
      rw [dite_eq_left h]
      exact Classical.choose_spec (hcover i h.1 h.2)
    have ec (i : I) : ∃ σ : Nat → Term Symbol, (P (e i)).subst σ = P i := by
      by_cases h : H i
      · exact (eh i h).2
      · refine ⟨Term.var,?_⟩
        unfold e
        rw [dite_eq_right h,Clause.subst_var]
    let σ : I → Nat → Term Symbol := fun i => Classical.choose (ec i)
    let γ := δ.reindex e
    obtain ⟨hg,hgR⟩ := reindex_ordered_scalar P e σ
      (fun i => Classical.choose_spec (ec i)) A δ ha he
    have hvn : ∀ j ∈ γ.instances, v j ≠ 0 := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      by_cases h : H i
      · rw [(eh i h).1]
        exact ENNReal.top_ne_zero
      · have hsame : w i = v i := by
          by_contra hne
          exact h ⟨hn i hi,hne⟩
        unfold e
        rw [dite_eq_right h,← hsame]
        exact hn i hi
    have hvt : ∃ j ∈ γ.instances, v j = ∞ := by
      obtain ⟨i,hi,hne⟩ := hchanged
      exact ⟨e i,List.mem_map.mpr ⟨i,hi,rfl⟩,(eh i ⟨hn i hi,hne⟩).1⟩
    have hwγ : groupoidWeight v γ = ∞ := by
      unfold groupoidWeight interactionWeight
      rw [list_weight_top v γ.instances hvn hvt]
      exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)
    let j := EnrichedExecution.mk X A γ hg
    have hj : LabelledClause.Variant (EnrichedExecution.residual X A j) [] := by
      have hr := EnrichedExecution.residual_mk X A γ hg
      rw [hgR] at hr
      exact hr.symm
    refine ⟨⟨j,hj⟩,?_⟩
    exact (groupoidWeight_rep_mk X v A hg).trans hwγ

end MaskedDeletion


/-! ## Deleting masked flows while retaining arbitrary tests -/

section FlowDeletion
universe u u'
variable {I : Type u} {K : Type u'} [Fintype I]

def FlowMasked (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (i : I) : Prop :=
  ∃ j, Instance (pack (P i)) (pack (P j)) ∧
    ¬ Instance (pack (P j)) (pack (P i)) ∧ w j = ∞

noncomputable def retainedFlowWeight (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (i : I) : ℝ≥0∞ := by
  classical
  exact if FlowMasked P w i then 0 else w i

omit [Fintype I] in
theorem retainedFlowWeight_le (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (i : I) : retainedFlowWeight P w i ≤ w i := by
  classical
  unfold retainedFlowWeight
  split
  · exact zero_le
  · exact le_rfl

/-- Every strictly masked source index is covered by an infinite
source index that survives deletion. This works before aggregating
duplicate variants. -/
theorem retainedFlow_cover (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (i : I) (hm : FlowMasked P w i) :
    ∃ j, retainedFlowWeight P w j = ∞ ∧ Instance (pack (P i)) (pack (P j)) := by
  classical
  obtain ⟨j,hij,_,hj⟩ := hm
  let T := (Finset.univ.filter (fun k => w k = ∞)).image (fun k => pack (P k))
  have hjT : pack (P j) ∈ T.toList := Finset.mem_toList.mpr
    (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩)
  obtain ⟨t,ht,hjt⟩ := maximal_above T.toList (pack (P j)) hjT
  obtain ⟨k,hk,hkt⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ht.1)
  have hki := (Finset.mem_filter.mp hk).2
  have hnot : ¬ FlowMasked P w k := by
    rintro ⟨l,hkl,hlk,hl⟩
    have hlT : pack (P l) ∈ T.toList := Finset.mem_toList.mpr
      (Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩)
    apply hlk
    rw [hkt]
    exact ht.2 _ hlT (hkt ▸ hkl)
  refine ⟨k,?_,?_⟩
  · unfold retainedFlowWeight
    rw [ite_eq_right hnot,hki]
  · rw [hkt]
    exact hij.trans hjt

theorem flowClause_ordered_instance (a b : Symbol)
    (p q : GroundProbe.Pair Symbol) (h : Instance (pack p) (pack q)) :
    ∃ σ : Nat → Term Symbol,
      (GroundProbe.flowClause a b q.1 q.2).subst σ =
        GroundProbe.flowClause a b p.1 p.2 := by
  obtain ⟨σ,h₁,h₂⟩ := (pack_instance p q).mp h
  exact ⟨σ,by simp [GroundProbe.flowClause,Clause.subst,Item.subst,Literal.subst,h₁,h₂]⟩

/-- Masked forward flows can be given weight zero in any context.
The context can contain arbitrary clauses, including source scalars;
its weights and index type are unchanged. -/
theorem contextual_flow_deletion [DecidableEq Symbol]
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim (retainedFlowWeight P w) c) A [] := by
  classical
  apply scalar_weightedExecution_masked
  · intro i
    cases i with
    | inl i => exact retainedFlowWeight_le P w i
    | inr k => exact le_rfl
  · intro i _ hne
    cases i with
    | inr k => exact False.elim (hne rfl)
    | inl i =>
      have hm : FlowMasked P w i := by
        by_contra hn
        apply hne
        change w i = retainedFlowWeight P w i
        unfold retainedFlowWeight
        rw [ite_eq_right hn]
      obtain ⟨j,hj,hij⟩ := retainedFlow_cover P w i hm
      obtain ⟨σ,hσ⟩ := flowClause_ordered_instance a b (P i) (P j) hij
      exact ⟨Sum.inl j,hj,σ,hσ⟩

end FlowDeletion


/-! ## Finite colour-assignment fibre summation

The remaining aggregation problem is different from deleting masked
weights: merging source labels changes stabilizers. The algebraic
identity below separates that orbit-counting obligation from the
product of sums of possible colours at each instance.
-/

theorem coloured_fibre_sum {N : Type*} [Fintype N] [DecidableEq N]
    {F : N → Type*} [∀ n, Fintype (F n)]
    {Y : Type*} [DecidableEq Y]
    (c : ((n : N) → F n) → Y) (W : Y → ℝ≥0∞)
    (w : (n : N) → F n → ℝ≥0∞) (a : Y → ℕ) (m : ℕ)
    (hw : ∀ f, W (c f) = ∏ n, w n (f n))
    (hcard : ∀ y ∈ Finset.univ.image c,
      (Finset.univ.filter fun f => c f = y).card * a y = m) :
    (∏ n, ∑ i : F n, w n i) / (m : ℝ≥0∞) =
      ∑ y ∈ Finset.univ.image c, W y / (a y : ℝ≥0∞) := by
  classical
  have he := QuantitativeCycle.weighted_fibre_sum c W a m hcard
  have hs : (∑ f, W (c f)) = ∏ n, ∑ i : F n, w n i := by
    calc (∑ f, W (c f)) = ∑ f : (n : N) → F n, ∏ n, w n (f n) :=
      Finset.sum_congr rfl (fun f _ => hw f)
    _ = _ := (Fintype.prod_sum w).symm
  rw [hs] at he
  exact he


/-! ## Colourings of a fixed coarse interaction -/

section Colourings
universe u u'
variable {I : Type u} {J : Type u'} (e : I → J) (Γ : Interaction J)

/-- A refinement of source labels, independently at every vertex of
the coarse interaction. No global section of e is required. -/
abbrev Colouring := (n : Fin Γ.instances.length) → {i : I // e i = Γ.instances[n]}

def colourInteraction (f : Colouring e Γ) : Interaction I :=
  ⟨List.ofFn (fun n => (f n).val),Γ.links⟩

theorem colour_length (f : Colouring e Γ) :
    (colourInteraction e Γ f).instances.length = Γ.instances.length := by
  simp [colourInteraction]

/-- Transport vertex indices without changing their numerical values. -/
def colourPos (f : Colouring e Γ) :
    Fin Γ.instances.length ≃ Fin (colourInteraction e Γ f).instances.length :=
  { toFun := fun n => ⟨n.val, (colour_length e Γ f).symm ▸ n.isLt⟩
    invFun := fun n => ⟨n.val, colour_length e Γ f ▸ n.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem colour_index (f : Colouring e Γ) (n : Fin Γ.instances.length) :
    (colourInteraction e Γ f).instances[colourPos e Γ f n] = (f n).val := by
  simp [colourInteraction,colourPos]
  rfl

theorem colour_index_symm (f : Colouring e Γ)
    (n : Fin (colourInteraction e Γ f).instances.length) :
    (colourInteraction e Γ f).instances[n] = (f ((colourPos e Γ f).symm n)).val := by
  have h := colour_index e Γ f ((colourPos e Γ f).symm n)
  simpa only [Equiv.apply_symm_apply] using h

theorem colour_reindex (f : Colouring e Γ) :
    (colourInteraction e Γ f).reindex e = Γ := by
  cases Γ with
  | mk L E =>
    change Interaction.mk ((List.ofFn (fun n => (f n).val)).map e) E =
      Interaction.mk L E
    congr 1
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp only [List.getElem_ofFn]
      exact (f ⟨n,h₂⟩).property

/-- The coarse automorphism group acts by transporting each colour to
the image vertex; the inverse permutation reads the old colour. -/
instance colourAction : MulAction (InstanceIso Γ Γ) (Colouring e Γ) where
  smul g f n := ⟨(f (g.toEquiv.symm n)).val,
    (f (g.toEquiv.symm n)).property.trans (by
      have h := g.index_eq (g.toEquiv.symm n)
      simpa only [Equiv.apply_symm_apply] using h.symm)⟩
  one_smul f := by
    funext n
    apply Subtype.ext
    rfl
  mul_smul g h f := by
    funext n
    apply Subtype.ext
    rfl

theorem colour_smul_val (g : InstanceIso Γ Γ) (f : Colouring e Γ)
    (n : Fin Γ.instances.length) :
    ((g • f) n).val = (f (g.toEquiv.symm n)).val := rfl

/-- A coarse automorphism carrying one colouring to another is an
isomorphism between the two refined interactions. -/
def colourIso (f h : Colouring e Γ) (g : InstanceIso Γ Γ)
    (hg : g • f = h) :
    InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ h) where
  toEquiv := (colourPos e Γ f).symm.trans (g.toEquiv.trans (colourPos e Γ h))
  index_eq n := by
    let m := (colourPos e Γ f).symm n
    change (colourInteraction e Γ h).instances[colourPos e Γ h (g.toEquiv m)] =
      (colourInteraction e Γ f).instances[n]
    have hh := colour_index e Γ h (g.toEquiv m)
    have hf := colour_index_symm e Γ f n
    have he : (h (g.toEquiv m)).val = (f m).val := by
      rw [← hg,colour_smul_val,Equiv.symm_apply_apply]
    exact hh.trans (he.trans hf.symm)
  linked_iff n m p q := by
    let n' := (colourPos e Γ f).symm n
    let m' := (colourPos e Γ f).symm m
    exact g.linked_iff n' m' p q

/-- Conversely, an isomorphism of refinements induces a coarse
automorphism with the same action on vertex positions. -/
def coarseIso (f h : Colouring e Γ)
    (g : InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ h)) :
    InstanceIso Γ Γ where
  toEquiv := (colourPos e Γ f).trans (g.toEquiv.trans (colourPos e Γ h).symm)
  index_eq n := by
    let m := (colourPos e Γ h).symm (g.toEquiv (colourPos e Γ f n))
    have he := g.index_eq (colourPos e Γ f n)
    change (colourInteraction e Γ h).instances[g.toEquiv (colourPos e Γ f n)] =
      (colourInteraction e Γ f).instances[colourPos e Γ f n] at he
    have hh := colour_index_symm e Γ h (g.toEquiv (colourPos e Γ f n))
    have hf := colour_index e Γ f n
    have he' : (h m).val = (f n).val := hh.symm.trans (he.trans hf)
    exact (h m).property.symm.trans ((congrArg e he').trans (f n).property)
  linked_iff n m p q := by
    exact g.linked_iff (colourPos e Γ f n) (colourPos e Γ f m) p q

theorem coarseIso_smul (f h : Colouring e Γ)
    (g : InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ h)) :
    coarseIso e Γ f h g • f = h := by
  funext n
  apply Subtype.ext
  rw [colour_smul_val]
  let m := (coarseIso e Γ f h g).toEquiv.symm n
  have he := g.index_eq (colourPos e Γ f m)
  have hm : g.toEquiv (colourPos e Γ f m) = colourPos e Γ h n := by
    have hh := (coarseIso e Γ f h g).toEquiv.apply_symm_apply n
    change (colourPos e Γ h).symm (g.toEquiv (colourPos e Γ f m)) = n at hh
    exact (Equiv.symm_apply_eq _).mp hh
  have hh := colour_index_symm e Γ h (g.toEquiv (colourPos e Γ f m))
  have hf := colour_index e Γ f m
  have he' := hh.symm.trans (he.trans hf)
  have he'' : (colourPos e Γ h).symm (g.toEquiv (colourPos e Γ f m)) = n := by
    rw [hm,Equiv.symm_apply_apply]
  rw [he''] at he'
  exact he'.symm

theorem colour_orbit_iff (f h : Colouring e Γ) :
    h ∈ MulAction.orbit (InstanceIso Γ Γ) f ↔
      Nonempty (InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ h)) := by
  rw [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g,hg⟩ => ⟨colourIso e Γ f h g hg⟩,
    fun ⟨g⟩ => ⟨coarseIso e Γ f h g,coarseIso_smul e Γ f h g⟩⟩


/-- Colour-preserving coarse automorphisms are exactly the refined
automorphisms. Both maps keep the same finite vertex permutation. -/
def colourStabilizerEquiv (f : Colouring e Γ) :
    MulAction.stabilizer (InstanceIso Γ Γ) f ≃
      InstanceIso (colourInteraction e Γ f) (colourInteraction e Γ f) where
  toFun g := colourIso e Γ f f g.val (MulAction.mem_stabilizer_iff.mp g.property)
  invFun g := ⟨coarseIso e Γ f f g,
    MulAction.mem_stabilizer_iff.mpr (coarseIso_smul e Γ f f g)⟩
  left_inv g := by
    apply Subtype.ext
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    change (colourPos e Γ f).symm
      (colourPos e Γ f (g.val.toEquiv
        ((colourPos e Γ f).symm (colourPos e Γ f n)))) = g.val.toEquiv n
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  right_inv g := by
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    change colourPos e Γ f
      ((colourPos e Γ f).symm (g.toEquiv
        (colourPos e Γ f ((colourPos e Γ f).symm n)))) = g.toEquiv n
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem colour_card_stabilizer (f : Colouring e Γ) :
    Nat.card (MulAction.stabilizer (InstanceIso Γ Γ) f) =
      InstanceIso.autCard (colourInteraction e Γ f) :=
  Nat.card_congr (colourStabilizerEquiv e Γ f)

/-- Finite colour orbit size compensates exactly for the change
of automorphism order. This uses the actual core interactions, not
an abstract replacement for their automorphism groups. -/
theorem colour_orbit_card (f : Colouring e Γ) :
    (MulAction.orbit (InstanceIso Γ Γ) f).ncard *
      InstanceIso.autCard (colourInteraction e Γ f) =
      InstanceIso.autCard Γ := by
  rw [← colour_card_stabilizer e Γ f,← MulAction.index_stabilizer,
    mul_comm,Subgroup.card_mul_index]
  rfl


/-- Every refined interaction whose forgotten labels are isomorphic
to the coarse representative is isomorphic to a colouring of that
representative. Pull the original labels back along the coarse
isomorphism; links are transported without changing port positions. -/
theorem exists_colour_of_reindex_iso (δ : Interaction I)
    (h : InstanceIso Γ (δ.reindex e)) :
    ∃ f : Colouring e Γ, Nonempty (InstanceIso (colourInteraction e Γ f) δ) := by
  have hlen : (δ.reindex e).instances.length = δ.instances.length := by simp
  let k : Fin (δ.reindex e).instances.length ≃ Fin δ.instances.length :=
    { toFun := fun n => ⟨n.val, hlen ▸ n.isLt⟩
      invFun := fun n => ⟨n.val, hlen.symm ▸ n.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g := h.toEquiv.trans k
  let f : Colouring e Γ := fun n =>
    ⟨δ.instances[g n],by
      have he := h.index_eq n
      change (δ.instances.map e)[(h.toEquiv n).val] = Γ.instances[n] at he
      rw [List.getElem_map] at he
      exact he⟩
  refine ⟨f,⟨{
    toEquiv := (colourPos e Γ f).symm.trans g
    index_eq := ?_
    linked_iff := ?_ }⟩⟩
  · intro n
    exact (colour_index_symm e Γ f n).symm
  · intro n m p q
    exact h.linked_iff ((colourPos e Γ f).symm n)
      ((colourPos e Γ f).symm m) p q

end Colourings


/-! ## Mapping actual interaction quotients -/

section CoarseClasses
universe u u'
variable {I : Type u} {J : Type u'}
variable (e : I → J) (P : I → Clause Symbol) (Q : J → Clause Symbol)
variable (he : ∀ i, Q (e i) = P i) (hs : Function.Surjective e)
variable (A : Symbol → Prop)

include he hs in
theorem coarse_accepted (δ : Interaction I)
    (h : (EnrichedObject.embed P).Accepted A δ) :
    (EnrichedObject.embed Q).Accepted A (δ.reindex e) :=
  EnrichedObject.accepted_embed.mpr
    ((Interaction.accepted_reindex_iff he hs A .maximal δ).mpr
      (EnrichedObject.accepted_embed.mp h))

include he hs in
/-- Forget the refined source labels on the actual execution
quotient. Surjectivity preserves the maximal partner condition. -/
def coarseClass :
    EnrichedExecution (EnrichedObject.embed P) A →
      EnrichedExecution (EnrichedObject.embed Q) A :=
  Quotient.lift
    (fun x => EnrichedExecution.mk _ A (x.val.reindex e)
      (coarse_accepted e P Q he hs A x.val x.property))
    (fun _ _ h => (EnrichedExecution.mk_eq_mk _ A).mpr
      (Interaction.Isomorphic.reindex e h))

theorem coarseClass_mk (δ : Interaction I)
    (h : (EnrichedObject.embed P).Accepted A δ) :
    coarseClass e P Q he hs A (EnrichedExecution.mk _ A δ h) =
      EnrichedExecution.mk _ A (δ.reindex e)
        (coarse_accepted e P Q he hs A δ h) := rfl

variable (Γ : Interaction J) (hΓ : (EnrichedObject.embed Q).Accepted A Γ)

include he hs hΓ in
theorem colour_accepted (f : Colouring e Γ) :
    (EnrichedObject.embed P).Accepted A (colourInteraction e Γ f) := by
  apply EnrichedObject.accepted_embed.mpr
  apply (Interaction.accepted_reindex_iff he hs A .maximal (colourInteraction e Γ f)).mp
  rw [colour_reindex e Γ f]
  exact EnrichedObject.accepted_embed.mp hΓ

include he hs hΓ in
/-- Assigning colours at all vertices gives an actual refined class
over the chosen coarse interaction. -/
def colourClass (f : Colouring e Γ) :
    EnrichedExecution (EnrichedObject.embed P) A :=
  EnrichedExecution.mk _ A (colourInteraction e Γ f)
    (colour_accepted e P Q he hs A Γ hΓ f)

theorem coarse_colourClass (f : Colouring e Γ) :
    coarseClass e P Q he hs A (colourClass e P Q he hs A Γ hΓ f) =
      EnrichedExecution.mk _ A Γ hΓ := by
  unfold colourClass
  rw [coarseClass_mk]
  apply (EnrichedExecution.mk_eq_mk _ A).mpr
  rw [colour_reindex e Γ f]
  exact Interaction.Isomorphic.refl Γ

/-- The fibres of the colour-to-class map are precisely the orbits
of the actual coarse automorphism group. -/
theorem colourClass_eq_iff (f g : Colouring e Γ) :
    colourClass e P Q he hs A Γ hΓ g = colourClass e P Q he hs A Γ hΓ f ↔
      g ∈ MulAction.orbit (InstanceIso Γ Γ) f := by
  unfold colourClass
  rw [EnrichedExecution.mk_eq_mk,colour_orbit_iff]
  have hf := linksAtInstances_of_admissible
    (EnrichedObject.accepted_embed.mp (colour_accepted e P Q he hs A Γ hΓ f)).admissible
  have hg := linksAtInstances_of_admissible
    (EnrichedObject.accepted_embed.mp (colour_accepted e P Q he hs A Γ hΓ g)).admissible
  exact ⟨fun h => (isomorphic_iff_nonempty_instanceIso hf hg).mp h.symm,
    fun h => ((isomorphic_iff_nonempty_instanceIso hf hg).mpr h).symm⟩


/-- The colour map covers the entire fibre of the actual quotient
map, not just a subset of conveniently represented interactions. -/
theorem colourClass_surjective_fibre
    (c : EnrichedExecution (EnrichedObject.embed P) A)
    (hc : coarseClass e P Q he hs A c = EnrichedExecution.mk _ A Γ hΓ) :
    ∃ f : Colouring e Γ, colourClass e P Q he hs A Γ hΓ f = c := by
  obtain ⟨δ,hδ,rfl⟩ := EnrichedExecution.exists_mk _ A c
  rw [coarseClass_mk] at hc
  have hiso := (EnrichedExecution.mk_eq_mk _ A).mp hc
  obtain ⟨h⟩ := hiso.symm
  obtain ⟨f,⟨g⟩⟩ := exists_colour_of_reindex_iso e Γ δ (InstanceIso.ofIso h)
  refine ⟨f,?_⟩
  unfold colourClass
  apply (EnrichedExecution.mk_eq_mk _ A).mpr
  exact ⟨g.toIso
    (linksAtInstances_of_admissible
      (EnrichedObject.accepted_embed.mp (colour_accepted e P Q he hs A Γ hΓ f)).admissible)
    (linksAtInstances_of_admissible (EnrichedObject.accepted_embed.mp hδ).admissible)⟩

/-- The image of the finite colouring space is exactly the quotient
fibre. In particular the fibre is finite whenever source-index fibres
are finite, even if the whole source family is infinite. -/
theorem colourClass_image_eq_fibre [Fintype (Colouring e Γ)]
    [DecidableEq (EnrichedExecution (EnrichedObject.embed P) A)] :
    (↑(Finset.univ.image (colourClass e P Q he hs A Γ hΓ)) :
      Set (EnrichedExecution (EnrichedObject.embed P) A)) =
    {c | coarseClass e P Q he hs A c = EnrichedExecution.mk _ A Γ hΓ} := by
  classical
  ext c
  simp only [Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f,rfl⟩
    exact coarse_colourClass e P Q he hs A Γ hΓ f
  · exact colourClass_surjective_fibre e P Q he hs A Γ hΓ c


/-- The counting hypothesis of weighted fibre summation follows
from the actual coarse quotient map and its colour stabilizers. -/
theorem colourClass_card_fibre [Fintype (Colouring e Γ)]
    (f : Colouring e Γ) :
    letI := Classical.decEq (EnrichedExecution (EnrichedObject.embed P) A)
    (Finset.univ.filter (fun g =>
      colourClass e P Q he hs A Γ hΓ g = colourClass e P Q he hs A Γ hΓ f)).card *
      InstanceIso.autCard (EnrichedExecution.rep _ A
        (colourClass e P Q he hs A Γ hΓ f)) = InstanceIso.autCard Γ := by
  classical
  let F := Finset.univ.filter (fun g =>
    colourClass e P Q he hs A Γ hΓ g = colourClass e P Q he hs A Γ hΓ f)
  have hF : (↑F : Set (Colouring e Γ)) = MulAction.orbit (InstanceIso Γ Γ) f := by
    ext g
    simp only [F,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    exact colourClass_eq_iff e P Q he hs A Γ hΓ f g
  have hacc := colour_accepted e P Q he hs A Γ hΓ f
  have hrep := EnrichedExecution.rep_accepted (EnrichedObject.embed P) A
    (colourClass e P Q he hs A Γ hΓ f)
  have hiso := EnrichedExecution.isomorphic_rep (EnrichedObject.embed P) A
    (colourInteraction e Γ f) hacc
  have hcard := InstanceIso.autCard_eq_of_isomorphic
    (linksAtInstances_of_admissible (EnrichedObject.accepted_embed.mp hacc).admissible)
    (linksAtInstances_of_admissible (EnrichedObject.accepted_embed.mp hrep).admissible)
    hiso
  change F.card * InstanceIso.autCard (EnrichedExecution.rep _ A
    (colourClass e P Q he hs A Γ hΓ f)) = _
  rw [hcard,← Set.ncard_coe_finset,hF]
  exact colour_orbit_card e Γ f


/-- Aggregate weights in finite source-index fibres. The whole
index type need not be finite (e.g. an arbitrary unchanged test). -/
noncomputable def coarseWeight [∀ j : J, Fintype {i : I // e i = j}]
    (w : I → ℝ≥0∞) (j : J) : ℝ≥0∞ :=
  ∑ i : {i : I // e i = j}, w i.val

/-- The total weight of the refined classes over one coarse class
equals its groupoid weight with aggregated coefficients. The
finite image is the entire coarse fibre by colourClass_image_eq_fibre. -/
theorem colourClass_weighted_sum
    [∀ j : J, Fintype {i : I // e i = j}] (w : I → ℝ≥0∞) :
    letI := Classical.decEq (EnrichedExecution (EnrichedObject.embed P) A)
    groupoidWeight (coarseWeight e w) Γ =
      ∑ c ∈ Finset.univ.image (colourClass e P Q he hs A Γ hΓ),
        groupoidWeight w (EnrichedExecution.rep _ A c) := by
  classical
  let c := colourClass e P Q he hs A Γ hΓ
  let W (k : EnrichedExecution (EnrichedObject.embed P) A) :=
    interactionWeight w (EnrichedExecution.rep _ A k)
  let a (k : EnrichedExecution (EnrichedObject.embed P) A) :=
    InstanceIso.autCard (EnrichedExecution.rep _ A k)
  have hw (f : Colouring e Γ) : W (c f) =
      ∏ n : Fin Γ.instances.length, w (f n).val := by
    have ha := colour_accepted e P Q he hs A Γ hΓ f
    have hi := EnrichedExecution.isomorphic_rep (EnrichedObject.embed P) A
      (colourInteraction e Γ f) ha
    obtain ⟨g⟩ := hi
    change interactionWeight w (EnrichedExecution.rep _ A (EnrichedExecution.mk _ A (colourInteraction e Γ f) ha)) = _
    rw [interactionWeight_eq (InstanceIso.ofIso g)]
    unfold interactionWeight
    rw [← Fin.prod_univ_fun_getElem]
    refine Fintype.prod_equiv (colourPos e Γ f).symm _ _ (fun n => ?_)
    exact congrArg w (colour_index_symm e Γ f n)
  have hcard : ∀ y ∈ Finset.univ.image c,
      (Finset.univ.filter fun f => c f = y).card * a y =
        InstanceIso.autCard Γ := by
    intro y hy
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hy
    exact colourClass_card_fibre e P Q he hs A Γ hΓ f
  have hsum := coloured_fibre_sum c W (fun _ i => w i.val) a
    (InstanceIso.autCard Γ) hw hcard
  unfold groupoidWeight interactionWeight
  rw [← Fin.prod_univ_fun_getElem]
  exact hsum


/-- Empty labelled clauses are precisely those with empty values. -/
private theorem labelled_values_nil_iff (R : LabelledClause Symbol) :
    R.values = [] ↔ R = [] := by
  cases R <;> simp [LabelledClause.values]

private theorem labelled_variant_empty_iff (R : LabelledClause Symbol) :
    LabelledClause.Variant R [] ↔ R = [] := by
  constructor
  · intro h
    obtain ⟨ρ,hρ⟩ := h.1
    have hl := hρ.length_eq
    simpa [LabelledClause.instantiate] using hl
  · rintro rfl
    exact LabelledClause.Variant.refl _

/-- Exact ordered reindexing preserves the scalar residual fibre. -/
theorem coarseClass_scalar_iff [DecidableEq Symbol]
    (c : EnrichedExecution (EnrichedObject.embed P) A) :
    LabelledClause.Variant
      (EnrichedExecution.residual (EnrichedObject.embed P) A c) [] ↔
    LabelledClause.Variant
      (EnrichedExecution.residual (EnrichedObject.embed Q) A
        (coarseClass e P Q he hs A c)) [] := by
  obtain ⟨δ,hδ,rfl⟩ := EnrichedExecution.exists_mk _ A c
  rw [coarseClass_mk]
  have h₁ := EnrichedExecution.residual_mk (EnrichedObject.embed P) A δ hδ
  have h₂ := EnrichedExecution.residual_mk (EnrichedObject.embed Q) A
    (δ.reindex e) (coarse_accepted e P Q he hs A δ hδ)
  have hbare : (δ.reindex e).resolvent Q = δ.resolvent P :=
    Interaction.resolvent_reindex he δ
  have hv₁ := EnrichedObject.residual_embed_values (P := P) δ
  have hv₂ := EnrichedObject.residual_embed_values (P := Q) (δ.reindex e)
  have heq : (EnrichedObject.embed P).residual δ = [] ↔
      (EnrichedObject.embed Q).residual (δ.reindex e) = [] := by
    rw [← labelled_values_nil_iff,← labelled_values_nil_iff,hv₁,hv₂,hbare]
  constructor
  · intro h
    have hn := (labelled_variant_empty_iff _).mp (h₁.trans h)
    have hn' := heq.mp hn
    rw [hn'] at h₂
    exact h₂.symm
  · intro h
    have hn := (labelled_variant_empty_iff _).mp (h₂.trans h)
    have hn' := heq.mpr hn
    rw [hn'] at h₁
    exact h₁.symm

/-- The per-class finite sum is the unrestricted sum over the actual
coarse fibre. This is a change of indexing, not a convergence claim. -/
theorem coarseClass_tsum_fibre
    [∀ j : J, Fintype {i : I // e i = j}] (w : I → ℝ≥0∞)
    (d : EnrichedExecution (EnrichedObject.embed Q) A) :
    (∑' c : {c : EnrichedExecution (EnrichedObject.embed P) A //
      coarseClass e P Q he hs A c = d},
      groupoidWeight w (EnrichedExecution.rep _ A c.val)) =
      groupoidWeight (coarseWeight e w) (EnrichedExecution.rep _ A d) := by
  classical
  let Γ := EnrichedExecution.rep (EnrichedObject.embed Q) A d
  let hΓ := EnrichedExecution.rep_accepted (EnrichedObject.embed Q) A d
  let F := Finset.univ.image (colourClass e P Q he hs A Γ hΓ)
  have hF : (↑F : Set (EnrichedExecution (EnrichedObject.embed P) A)) =
      {c | coarseClass e P Q he hs A c = d} := by
    have h := colourClass_image_eq_fibre e P Q he hs A Γ hΓ
    rw [EnrichedExecution.mk_rep] at h
    exact h
  calc (∑' c : {c : EnrichedExecution (EnrichedObject.embed P) A //
        coarseClass e P Q he hs A c = d},
        groupoidWeight w (EnrichedExecution.rep _ A c.val)) =
      ∑' c : {c // c ∈ F}, groupoidWeight w (EnrichedExecution.rep _ A c.val) :=
        by
          change (∑' c : ({c | coarseClass e P Q he hs A c = d} :
            Set (EnrichedExecution (EnrichedObject.embed P) A)),
              groupoidWeight w (EnrichedExecution.rep _ A c.val)) =
            ∑' c : (↑F : Set (EnrichedExecution (EnrichedObject.embed P) A)),
              groupoidWeight w (EnrichedExecution.rep _ A c.val)
          rw [hF]
    _ = ∑ c ∈ F, groupoidWeight w (EnrichedExecution.rep _ A c) := by
      rw [tsum_fintype]
      simpa only [Finset.univ_eq_attach] using (Finset.sum_attach F (fun c => groupoidWeight w (EnrichedExecution.rep _ A c)))
    _ = groupoidWeight (coarseWeight e w) Γ :=
      (colourClass_weighted_sum e P Q he hs A Γ hΓ w).symm

include he hs in
/-- Global scalar aggregation for a surjective map of exactly equal
ordered clauses with finite source-index fibres. Infinite execution
sums, zero coefficients and infinite coefficients are all allowed. -/
theorem scalar_weightedExecution_aggregate [DecidableEq Symbol]
    [∀ j : J, Fintype {i : I // e i = j}] (w : I → ℝ≥0∞) :
    weightedExecution (EnrichedObject.embed P) w A [] =
      weightedExecution (EnrichedObject.embed Q) (coarseWeight e w) A [] := by
  rw [weightedExecution_eq_tsum,weightedExecution_eq_tsum,
    ← (Equiv.sigmaFiberEquiv (coarseClass e P Q he hs A)).tsum_eq,
    ENNReal.tsum_sigma']
  refine tsum_congr fun d => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  by_cases hd : LabelledClause.Variant
      (EnrichedExecution.residual (EnrichedObject.embed Q) A d) []
  · rw [Set.indicator_of_mem (s := {d | LabelledClause.Variant
        (EnrichedExecution.residual (EnrichedObject.embed Q) A d) []}) hd,
      ← coarseClass_tsum_fibre e P Q he hs A w d]
    refine tsum_congr fun c => Set.indicator_of_mem ?_ _
    have h := coarseClass_scalar_iff e P Q he hs A c.val
    rw [c.property] at h
    exact h.mpr hd
  · rw [Set.indicator_of_notMem (s := {d | LabelledClause.Variant
        (EnrichedExecution.residual (EnrichedObject.embed Q) A d) []}) hd]
    refine ENNReal.tsum_eq_zero.2 fun c => Set.indicator_of_notMem (fun hc => hd ?_) _
    have h := coarseClass_scalar_iff e P Q he hs A c.val
    rw [c.property] at h
    exact h.mp hc

end CoarseClasses


/-! ## Scalar invariance under ordered mutual instantiation

No renaming algorithm is needed at this gate. The two ordered
substitution witnesses suffice to transfer solvability in both
directions on the same finite interaction. This does not assert
preservation of nonempty residuals.
-/
section OrderedVariants
universe u
variable {I : Type u} [DecidableEq Symbol]
variable (P Q : I → Clause Symbol) (A : Symbol → Prop)

abbrev ScalarClass (P : I → Clause Symbol) (A : Symbol → Prop) :=
  {c : EnrichedExecution (EnrichedObject.embed P) A //
    LabelledClause.Variant (EnrichedExecution.residual (EnrichedObject.embed P) A c) []}

/-- On the same instance list and links, ordered generalization
transfers scalar acceptance. -/
theorem ordered_scalar_transfer
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (δ : Interaction I) (ha : (EnrichedObject.embed P).Accepted A δ)
    (hr : (EnrichedObject.embed P).residual δ = []) :
    (EnrichedObject.embed Q).Accepted A δ ∧
      (EnrichedObject.embed Q).residual δ = [] := by
  classical
  obtain ⟨ρ,hρ⟩ := (EnrichedObject.accepted_embed.mp ha).solvable
  let σ : I → Nat → Term Symbol := fun i => Classical.choose (h i)
  let σ' : Nat → Nat → Term Symbol := fun n => (δ.instances[n]?).elim Term.var σ
  have hc : ∀ n i j, δ.instances[n]? = some i →
      δ.instances[n]? = some j → (Q j).subst (σ' n) = P i := by
    intro n i j hi hj
    have he : j = i := Option.some.inj (hj.symm.trans hi)
    subst j
    simpa only [σ',hi,Option.elim_some] using Classical.choose_spec (h i)
  obtain ⟨τ,ht⟩ := localAgreement_of_ordered_instances (P := P) (Q := Q)
    (δ := δ) (γ := δ) ρ σ' rfl hc
  exact ht.accepted_scalar rfl rfl hρ ha hr

noncomputable def scalarRep (c : ScalarClass P A) : Interaction I :=
  EnrichedExecution.rep (EnrichedObject.embed P) A c.val

theorem scalarRep_nil (c : ScalarClass P A) :
    (EnrichedObject.embed P).residual (scalarRep P A c) = [] :=
  (labelled_variant_empty_iff _).mp c.property

/-- Use an accepted scalar interaction as a member of its actual
scalar execution fibre. -/
noncomputable def scalarMk (δ : Interaction I)
    (ha : (EnrichedObject.embed P).Accepted A δ)
    (hr : (EnrichedObject.embed P).residual δ = []) : ScalarClass P A :=
  ⟨EnrichedExecution.mk _ A δ ha, by
    have h := EnrichedExecution.residual_mk (EnrichedObject.embed P) A δ ha
    rw [hr] at h
    exact h.symm⟩

theorem scalarMk_rep (c : ScalarClass P A) :
    scalarMk P A (scalarRep P A c)
      (EnrichedExecution.rep_accepted _ A c.val) (scalarRep_nil P A c) = c := by
  apply Subtype.ext
  exact EnrichedExecution.mk_rep _ A c.val

noncomputable def scalarTransfer
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (c : ScalarClass P A) : ScalarClass Q A :=
  scalarMk Q A (scalarRep P A c)
    (ordered_scalar_transfer P Q A h _ (EnrichedExecution.rep_accepted _ A c.val)
      (scalarRep_nil P A c)).1
    (ordered_scalar_transfer P Q A h _ (EnrichedExecution.rep_accepted _ A c.val)
      (scalarRep_nil P A c)).2

theorem scalarTransfer_iso
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (c : ScalarClass P A) :
    (scalarRep P A c).Isomorphic (scalarRep Q A (scalarTransfer P Q A h c)) :=
  EnrichedExecution.isomorphic_rep _ A _ _

/-- Mutual ordered instances yield inverse maps on the scalar
quotient. The representative choices do not affect the result. -/
theorem scalarTransfer_inverse
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (h' : ∀ i, ∃ σ : Nat → Term Symbol, (P i).subst σ = Q i)
    (c : ScalarClass P A) :
    scalarTransfer Q P A h' (scalarTransfer P Q A h c) = c := by
  apply Subtype.ext
  change EnrichedExecution.mk (EnrichedObject.embed P) A
    (scalarRep Q A (scalarTransfer P Q A h c)) _ = c.val
  rw [← EnrichedExecution.mk_rep (EnrichedObject.embed P) A c.val]
  apply (EnrichedExecution.mk_eq_mk _ A).mpr
  exact (scalarTransfer_iso P Q A h c).symm

noncomputable def scalarVariantEquiv
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (h' : ∀ i, ∃ σ : Nat → Term Symbol, (P i).subst σ = Q i) :
    ScalarClass P A ≃ ScalarClass Q A where
  toFun := scalarTransfer P Q A h
  invFun := scalarTransfer Q P A h'
  left_inv := scalarTransfer_inverse P Q A h h'
  right_inv := scalarTransfer_inverse Q P A h' h

/-- Ordered mutual instantiation preserves the exact scalar
measurement at every selection, with arbitrary source weights. -/
theorem scalar_weightedExecution_ordered_variants
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (h' : ∀ i, ∃ σ : Nat → Term Symbol, (P i).subst σ = Q i)
    (w : I → ℝ≥0∞) :
    weightedExecution (EnrichedObject.embed P) w A [] =
      weightedExecution (EnrichedObject.embed Q) w A [] := by
  let E := scalarVariantEquiv P Q A h h'
  change (∑' c : ScalarClass P A, groupoidWeight w (scalarRep P A c)) =
    ∑' c : ScalarClass Q A, groupoidWeight w (scalarRep Q A c)
  rw [← E.tsum_eq (fun c => groupoidWeight w (scalarRep Q A c))]
  apply tsum_congr
  intro c
  obtain ⟨g⟩ := scalarTransfer_iso P Q A h c
  exact (groupoidWeight_eq (InstanceIso.ofIso g)).symm

end OrderedVariants


/-! ## Canonical pair representatives inside arbitrary contexts -/

noncomputable def pairRepresentative (p : GroundProbe.Pair Symbol) :
    GroundProbe.Pair Symbol :=
  match representative (pack p) with
  | .pair s t => (s,t)
  | _ => p

theorem pack_pairRepresentative (p : GroundProbe.Pair Symbol) :
    pack (pairRepresentative p) = representative (pack p) := by
  obtain ⟨ρ,hρ⟩ := (representative_variant (pack p)).1
  have he : representative (pack p) = .pair (p.1.subst ρ) (p.2.subst ρ) := hρ.symm
  unfold pairRepresentative
  rw [he]
  rfl

theorem pairRepresentative_variant (p : GroundProbe.Pair Symbol) :
    Variant (pack (pairRepresentative p)) (pack p) := by
  rw [pack_pairRepresentative]
  exact representative_variant _

/-- Canonicalize each source pair independently before merging its
duplicate labels. The context is arbitrary and remains unchanged. -/
theorem contextual_pair_representatives [DecidableEq Symbol]
    {I K : Type*} (a b : Symbol) (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (C : K → Clause Symbol) (c : K → ℝ≥0∞)
    (A : Symbol → Prop) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b
        (pairRepresentative (P i)).1 (pairRepresentative (P i)).2) C))
      (Sum.elim w c) A [] := by
  apply scalar_weightedExecution_ordered_variants
  · intro i
    cases i with
    | inl i =>
      exact flowClause_ordered_instance a b (P i) (pairRepresentative (P i))
        (pairRepresentative_variant (P i)).2
    | inr k => exact ⟨Term.var,Clause.subst_var _⟩
  · intro i
    cases i with
    | inl i =>
      exact flowClause_ordered_instance a b (pairRepresentative (P i)) (P i)
        (pairRepresentative_variant (P i)).1
    | inr k => exact ⟨Term.var,Clause.subst_var _⟩


/-! ## Zero-support extension of scalar execution

Maximal acceptance of arbitrary open interactions can depend on
unused clauses. Empty residuals avoid that issue: all occurrences
are already linked. No surjectivity assumption is necessary here.
-/

section ZeroExtension
universe u u'
variable {I : Type u} {J : Type u'} [DecidableEq Symbol]
variable (e : I → J) (P : I → Clause Symbol) (Q : J → Clause Symbol)
variable (A : Symbol → Prop)

/-- Scalar acceptance and emptiness transfer in both directions for
exact reindexing, even when the index map is not surjective. -/
theorem scalar_reindex_iff (he : ∀ i, Q (e i) = P i) (δ : Interaction I) :
    ((EnrichedObject.embed P).Accepted A δ ∧ (EnrichedObject.embed P).residual δ = []) ↔
    ((EnrichedObject.embed Q).Accepted A (δ.reindex e) ∧
      (EnrichedObject.embed Q).residual (δ.reindex e) = []) := by
  have hR : (EnrichedObject.embed P).residual δ = [] ↔
      (EnrichedObject.embed Q).residual (δ.reindex e) = [] := by
    rw [← labelled_values_nil_iff,← labelled_values_nil_iff,
      EnrichedObject.residual_embed_values,EnrichedObject.residual_embed_values,
      Interaction.resolvent_reindex he]
  have hp : δ.resolvent P = [] ↔ (EnrichedObject.embed P).residual δ = [] := by
    rw [← labelled_values_nil_iff,EnrichedObject.residual_embed_values]
  have hq : (δ.reindex e).resolvent Q = [] ↔
      (EnrichedObject.embed Q).residual (δ.reindex e) = [] := by
    rw [← labelled_values_nil_iff,EnrichedObject.residual_embed_values]
  have ha := Interaction.admissible_reindex_iff he A δ
  have hs := Interaction.solvable_reindex_iff he δ
  constructor
  · rintro ⟨h,hr⟩
    have h' := EnrichedObject.accepted_embed.mp h
    have hr' := hR.mp hr
    refine ⟨EnrichedObject.accepted_embed.mpr ⟨ha.mpr h'.admissible,
      hs.mpr h'.solvable,?_⟩,hr'⟩
    intro o l ho _
    exact (resolvent_nil_iff_all_linked.mp (hq.mpr hr')) o
      (Interaction.mem_occurrences_of_item_eq_some (Interaction.literal_eq_some.mp ho))
  · rintro ⟨h,hr⟩
    have h' := EnrichedObject.accepted_embed.mp h
    have hr' := hR.mpr hr
    refine ⟨EnrichedObject.accepted_embed.mpr ⟨ha.mp h'.admissible,
      hs.mp h'.solvable,?_⟩,hr'⟩
    intro o l ho _
    exact (resolvent_nil_iff_all_linked.mp (hp.mpr hr')) o
      (Interaction.mem_occurrences_of_item_eq_some (Interaction.literal_eq_some.mp ho))

noncomputable def scalarEmbed (he : ∀ i, Q (e i) = P i) (c : ScalarClass P A) :
    ScalarClass Q A :=
  scalarMk Q A ((scalarRep P A c).reindex e)
    ((scalar_reindex_iff e P Q A he _).mp
      ⟨EnrichedExecution.rep_accepted _ A c.val,scalarRep_nil P A c⟩).1
    ((scalar_reindex_iff e P Q A he _).mp
      ⟨EnrichedExecution.rep_accepted _ A c.val,scalarRep_nil P A c⟩).2

theorem scalarEmbed_iso (he : ∀ i, Q (e i) = P i) (c : ScalarClass P A) :
    ((scalarRep P A c).reindex e).Isomorphic
      (scalarRep Q A (scalarEmbed e P Q A he c)) :=
  EnrichedExecution.isomorphic_rep _ A _ _

/-- Injective reindexing reflects core isomorphisms. -/
theorem reindex_reflect_iso (hinj : Function.Injective e) {δ γ : Interaction I}
    (h : (δ.reindex e).Isomorphic (γ.reindex e)) : δ.Isomorphic γ := by
  obtain ⟨g⟩ := h
  refine ⟨{
    toFun := g.toFun
    invFun := g.invFun
    toFun_lt := fun n hn => by simpa using g.toFun_lt n (by simpa using hn)
    invFun_lt := fun n hn => by simpa using g.invFun_lt n (by simpa using hn)
    left_inv := fun n hn => g.left_inv n (by simpa using hn)
    right_inv := fun n hn => g.right_inv n (by simpa using hn)
    label := ?_
    links_fwd := g.links_fwd
    links_bwd := g.links_bwd }⟩
  intro n hn
  have h := g.label n (by simpa using hn)
  simp only [Interaction.reindex_instances,List.getElem?_map] at h
  cases h₁ : γ.instances[g.toFun n]? <;> cases h₂ : δ.instances[n]? <;>
    simp [h₁,h₂] at h ⊢
  exact hinj h

theorem scalarEmbed_injective (he : ∀ i, Q (e i) = P i)
    (hinj : Function.Injective e) : Function.Injective (scalarEmbed e P Q A he) := by
  intro c d h
  have hi := (scalarEmbed_iso e P Q A he c).trans
    ((show (scalarRep Q A (scalarEmbed e P Q A he c)).Isomorphic
        (scalarRep Q A (scalarEmbed e P Q A he d)) by rw [h]; exact Interaction.Isomorphic.refl _).trans
      (scalarEmbed_iso e P Q A he d).symm)
  apply Subtype.ext
  rw [← EnrichedExecution.mk_rep _ A c.val,← EnrichedExecution.mk_rep _ A d.val]
  apply (EnrichedExecution.mk_eq_mk _ A).mpr
  exact reindex_reflect_iso e hinj hi

/-- Any interaction all of whose labels are in the image can be
lifted literally, with the same list order and links. -/
theorem exists_reindex_of_mem_range (δ : Interaction J)
    (h : ∀ j ∈ δ.instances, j ∈ Set.range e) :
    ∃ γ : Interaction I, γ.reindex e = δ := by
  classical
  let f : Fin δ.instances.length → I := fun n =>
    Classical.choose (h δ.instances[n] (List.getElem_mem _))
  let γ : Interaction I := ⟨List.ofFn f,δ.links⟩
  refine ⟨γ,?_⟩
  cases δ with
  | mk L E =>
    change Interaction.mk ((List.ofFn f).map e) E = Interaction.mk L E
    congr 1
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp only [List.getElem_ofFn]
      exact Classical.choose_spec (h L[n] (List.getElem_mem h₂))

/-- Scalar classes that use only labels in the image of an extension
are themselves in the image of the scalar quotient map. -/
theorem scalarEmbed_range (he : ∀ i, Q (e i) = P i) (d : ScalarClass Q A)
    (h : ∀ j ∈ (scalarRep Q A d).instances, j ∈ Set.range e) :
    d ∈ Set.range (scalarEmbed e P Q A he) := by
  obtain ⟨γ,hγ⟩ := exists_reindex_of_mem_range e (scalarRep Q A d) h
  have hg := (scalar_reindex_iff e P Q A he γ).mpr (by
    rw [hγ]
    exact ⟨EnrichedExecution.rep_accepted _ A d.val,scalarRep_nil Q A d⟩)
  let c := scalarMk P A γ hg.1 hg.2
  refine ⟨c,?_⟩
  have hi : γ.Isomorphic (scalarRep P A c) :=
    EnrichedExecution.isomorphic_rep _ A _ _
  have hi' := (hi.reindex e).trans (scalarEmbed_iso e P Q A he c)
  rw [hγ] at hi'
  apply Subtype.ext
  rw [← EnrichedExecution.mk_rep _ A (scalarEmbed e P Q A he c).val,
    ← EnrichedExecution.mk_rep _ A d.val]
  exact (EnrichedExecution.mk_eq_mk _ A).mpr hi'.symm

/-- Adjoining arbitrary zero-weight clauses does not affect any
scalar observation. Unlike general maximal acceptance, scalar
acceptance does not depend on the availability of unused partners. -/
theorem scalar_weightedExecution_zero_extension
    (he : ∀ i, Q (e i) = P i) (hinj : Function.Injective e)
    (w : J → ℝ≥0∞) (hz : ∀ j ∉ Set.range e, w j = 0) :
    weightedExecution (EnrichedObject.embed P) (w ∘ e) A [] =
      weightedExecution (EnrichedObject.embed Q) w A [] := by
  classical
  let F := scalarEmbed e P Q A he
  let g (d : ScalarClass Q A) := groupoidWeight w (scalarRep Q A d)
  have hF : Function.Injective F := scalarEmbed_injective e P Q A he hinj
  have hsupport : Function.support g ⊆ Set.range F := by
    intro d hd
    apply scalarEmbed_range e P Q A he d
    intro j hj
    by_contra hn
    have hw : interactionWeight w (scalarRep Q A d) = 0 := by
      by_contra hn'
      exact ((list_weight_ne_zero w _).mp hn' j hj) (hz j hn)
    apply hd
    simp [g,groupoidWeight,hw]
  change (∑' c : ScalarClass P A, groupoidWeight (w ∘ e) (scalarRep P A c)) =
    ∑' d : ScalarClass Q A, g d
  rw [← hF.tsum_eq hsupport]
  apply tsum_congr
  intro c
  obtain ⟨iso⟩ := scalarEmbed_iso e P Q A he c
  change groupoidWeight (w ∘ e) (scalarRep P A c) =
    groupoidWeight w (scalarRep Q A (F c))
  calc _ = groupoidWeight w ((scalarRep P A c).reindex e) :=
      (QuantitativeCycle.groupoidWeight_reindex_injective e hinj _ w).symm
    _ = _ := (groupoidWeight_eq (InstanceIso.ofIso iso)).symm

end ZeroExtension


/-! ## Aggregation in a fixed arbitrary context -/
section ContextAggregation
universe u u' u''
variable {I : Type u} {J : Type u'} {K : Type u''} [Fintype I]

/-- The context labels are untouched by the coarse map. -/
def contextIndexMap (e : I → J) : I ⊕ K → J ⊕ K :=
  Sum.map e id

def contextLeftFibre (e : I → J) (j : J) :
    {x : I ⊕ K // contextIndexMap e x = Sum.inl j} ≃ {i : I // e i = j} where
  toFun x := by
    rcases x with ⟨i | k,h⟩
    · exact ⟨i,Sum.inl.inj h⟩
    · cases h
  invFun x := ⟨Sum.inl x.val,congrArg Sum.inl x.property⟩
  left_inv x := by
    rcases x with ⟨i | k,h⟩
    · rfl
    · cases h
  right_inv _ := rfl

def contextRightFibre (e : I → J) (k : K) :
    {x : I ⊕ K // contextIndexMap e x = Sum.inr k} ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨Sum.inr k,rfl⟩
  left_inv x := by
    rcases x with ⟨i | l,h⟩
    · cases h
    · have he : l = k := Sum.inr.inj h
      subst l
      rfl
  right_inv x := by cases x; rfl

@[instance_reducible] noncomputable def contextFintype (e : I → J) (j : J ⊕ K) :
    Fintype {x : I ⊕ K // contextIndexMap e x = j} := by
  classical
  cases j with
  | inl j => exact Fintype.ofEquiv _ (contextLeftFibre e j).symm
  | inr k => exact Fintype.ofEquiv _ (contextRightFibre e k).symm

theorem contextual_aggregate [DecidableEq Symbol]
    (e : I → J) (hs : Function.Surjective e)
    (P : I → Clause Symbol) (Q : J → Clause Symbol)
    (he : ∀ i, Q (e i) = P i)
    (w : I → ℝ≥0∞) (C : K → Clause Symbol) (c : K → ℝ≥0∞)
    (A : Symbol → Prop) :
    let _ := Classical.decEq J
    weightedExecution (EnrichedObject.embed (Sum.elim P C)) (Sum.elim w c) A [] =
      weightedExecution (EnrichedObject.embed (Sum.elim Q C))
        (Sum.elim (fun j => ∑ i ∈ Finset.univ.filter (fun i => e i = j), w i) c) A [] := by
  classical
  let E : I ⊕ K → J ⊕ K := contextIndexMap e
  let _ : ∀ j : J ⊕ K, Fintype {x : I ⊕ K // E x = j} :=
    contextFintype e
  have hE : Function.Surjective E := by
    intro j
    cases j with
    | inl j => obtain ⟨i,hi⟩ := hs j; exact ⟨Sum.inl i,congrArg Sum.inl hi⟩
    | inr k => exact ⟨Sum.inr k,rfl⟩
  have hQ : ∀ x, Sum.elim Q C (E x) = Sum.elim P C x := by
    intro x
    cases x with
    | inl i => exact he i
    | inr k => rfl
  rw [scalar_weightedExecution_aggregate E _ _ hQ hE A (Sum.elim w c)]
  congr 1
  funext j
  cases j with
  | inl j =>
    unfold coarseWeight
    change (∑ x : {x : I ⊕ K // contextIndexMap e x = Sum.inl j}, Sum.elim w c x.val) = _
    calc
      _ = ∑ i : {i : I // e i = j}, w i.val :=
        Fintype.sum_equiv (contextLeftFibre (K := K) e j)
          (fun x => Sum.elim w c x.val) (fun i => w i.val) (fun x => by
            rcases x with ⟨i | k,h⟩
            · rfl
            · cases h)
      _ = ∑ i ∈ Finset.univ.filter (fun i => e i = j), w i :=
        (Finset.sum_subtype (Finset.univ.filter (fun i => e i = j))
          (fun i => by simp) w).symm
  | inr k =>
    unfold coarseWeight
    change (∑ x : {x : I ⊕ K // contextIndexMap e x = Sum.inr k}, Sum.elim w c x.val) = _
    calc
      _ = ∑ _ : PUnit.{1}, c k :=
        Fintype.sum_equiv (contextRightFibre e k)
          (fun x => Sum.elim w c x.val) (fun _ => c k) (fun x => by
            rcases x with ⟨i | l,h⟩
            · cases h
            · exact congrArg c (Sum.inr.inj h))
      _ = _ := by simp

end ContextAggregation


/-! ## Common finite support normalization -/

section CommonSupport
universe u
variable {I K : Type u} [Fintype I]

/-- The default branch is never read on a support of packed pairs. -/
def unpackPair (s : Term Symbol) : GroundProbe.Pair Symbol :=
  match s with
  | .pair x y => (x,y)
  | _ => (.var 0,.var 0)

theorem unpack_pack (p : GroundProbe.Pair Symbol) : unpackPair (pack p) = p := by
  cases p
  rfl

theorem representativeSupport_witness (P : I → Term Symbol)
    (s : Term Symbol) (hs : s ∈ representativeSupport P) :
    ∃ i, representative (P i) = s := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hs
  exact ⟨i,hi⟩

theorem support_packed (P : I → GroundProbe.Pair Symbol)
    (s : Term Symbol) (hs : s ∈ representativeSupport (fun i => pack (P i))) :
    pack (unpackPair s) = s := by
  classical
  obtain ⟨i,rfl⟩ := representativeSupport_witness _ s hs
  rw [← pack_pairRepresentative (P i),unpack_pack]

variable [DecidableEq Symbol]

/-- First aggregate the canonical representative family on exactly
its own support. This is still the actual contextual scalar sum. -/
theorem contextual_aggregate_support
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) :
    let S := representativeSupport (fun i => pack (P i))
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun s : ↥S => GroundProbe.flowClause a b
        (unpackPair s.val).1 (unpackPair s.val).2) C))
      (Sum.elim (fun s : ↥S => aggregate (fun i => pack (P i)) w s.val) c) A [] := by
  classical
  let S := representativeSupport (fun i => pack (P i))
  let e : I → ↥S := fun i => ⟨representative (pack (P i)),mem_representativeSupport _ i⟩
  have he : Function.Surjective e := by
    intro s
    obtain ⟨i,hi⟩ := representativeSupport_witness _ s.val s.property
    exact ⟨i,Subtype.ext hi⟩
  rw [contextual_pair_representatives a b P w C c A]
  let L : I → Clause Symbol := fun i => GroundProbe.flowClause a b
    (pairRepresentative (P i)).1 (pairRepresentative (P i)).2
  let R : ↥S → Clause Symbol := fun s => GroundProbe.flowClause a b
    (unpackPair s.val).1 (unpackPair s.val).2
  have hR (i : I) : R (e i) = L i := by
    change GroundProbe.flowClause a b (unpackPair (representative (pack (P i)))).1
      (unpackPair (representative (pack (P i)))).2 = L i
    rw [← pack_pairRepresentative (P i),unpack_pack]
  have h := contextual_aggregate (I := I) (J := ↥S) (K := K) e he L R hR w C c A
  change weightedExecution (EnrichedObject.embed (Sum.elim L C)) (Sum.elim w c) A [] =
    weightedExecution (EnrichedObject.embed (Sum.elim R C))
      (Sum.elim (fun s : ↥S => aggregate (fun i => pack (P i)) w s.val) c) A []
  rw [h]
  congr 1
  funext s
  cases s with
  | inr k => rfl
  | inl s =>
    simp only [Sum.elim_inl]
    unfold aggregate
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    · intro i _
      rfl

/-- Extend the aggregated family to any larger finite packed support,
with zero coefficients at the extra indices. -/
theorem contextual_common_support
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop)
    (T : Finset (Term Symbol))
    (hT : representativeSupport (fun i => pack (P i)) ⊆ T) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun s : ↥T => GroundProbe.flowClause a b
        (unpackPair s.val).1 (unpackPair s.val).2) C))
      (Sum.elim (fun s : ↥T => aggregate (fun i => pack (P i)) w s.val) c) A [] := by
  classical
  rw [contextual_aggregate_support a b P w C c A]
  let S := representativeSupport (fun i => pack (P i))
  let e : ↥S ⊕ K → ↥T ⊕ K := Sum.map (fun s => ⟨s.val,hT s.property⟩) id
  let L : ↥S ⊕ K → Clause Symbol := Sum.elim (fun s => GroundProbe.flowClause a b
    (unpackPair s.val).1 (unpackPair s.val).2) C
  let R : ↥T ⊕ K → Clause Symbol := Sum.elim (fun s => GroundProbe.flowClause a b
    (unpackPair s.val).1 (unpackPair s.val).2) C
  let v : ↥T ⊕ K → ℝ≥0∞ := Sum.elim (fun s => aggregate (fun i => pack (P i)) w s.val) c
  have he : ∀ i, R (e i) = L i := by intro i; cases i <;> rfl
  have hi : Function.Injective e := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · have h' : (⟨x.val,hT x.property⟩ : ↥T) = ⟨y.val,hT y.property⟩ :=
        Sum.inl.inj (show (Sum.inl (⟨x.val,hT x.property⟩ : ↥T) : ↥T ⊕ K) =
          Sum.inl ⟨y.val,hT y.property⟩ from h)
      have hxy : x = y := Subtype.ext (congrArg (fun z : ↥T => z.val) h')
      rw [hxy]
    · change (Sum.inl (⟨x.val,hT x.property⟩ : ↥T) : ↥T ⊕ K) = Sum.inr y at h
      cases h
    · change (Sum.inr x : ↥T ⊕ K) = Sum.inl ⟨y.val,hT y.property⟩ at h
      cases h
    · exact congrArg Sum.inr (Sum.inr.inj (show (Sum.inr x : ↥T ⊕ K) = Sum.inr y from h))
  have hz : ∀ j ∉ Set.range e, v j = 0 := by
    intro j hj
    cases j with
    | inr k => exact False.elim (hj ⟨Sum.inr k,rfl⟩)
    | inl s =>
      apply aggregate_eq_zero_of_absent (fun i => pack (P i)) w S
        (mem_representativeSupport _) s.val
      intro hs
      exact hj ⟨Sum.inl ⟨s.val,hs⟩,congrArg Sum.inl (Subtype.ext rfl)⟩
  have H := scalar_weightedExecution_zero_extension e L R A he hi v hz
  have hv : v ∘ e = Sum.elim (fun s : ↥S => aggregate (fun i => pack (P i)) w s.val) c := by
    funext i
    cases i <;> rfl
  rw [hv] at H
  exact H


/-- Delete strictly masked weights after aggregation on the common
support. The retained weight is exactly the previously certified
symbolic normal weight, not another independently chosen normal form. -/
theorem contextual_normal_support
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop)
    (T : Finset (Term Symbol))
    (hT : representativeSupport (fun i => pack (P i)) ⊆ T)
    (hpack : ∀ s ∈ T, pack (unpackPair s) = s)
    (hfix : ∀ s ∈ T, representative s = s) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun s : ↥T => GroundProbe.flowClause a b
        (unpackPair s.val).1 (unpackPair s.val).2) C))
      (Sum.elim (fun s : ↥T => indexedNormal (fun i => pack (P i)) w s.val) c) A [] := by
  classical
  rw [contextual_common_support a b P w C c A T hT]
  let R : ↥T → GroundProbe.Pair Symbol := fun s => unpackPair s.val
  let v : ↥T → ℝ≥0∞ := fun s => aggregate (fun i => pack (P i)) w s.val
  have he (s : ↥T) : FlowMasked R v s ↔
      StrictMasked T (aggregate (fun i => pack (P i)) w) s.val := by
    constructor
    · rintro ⟨t,hst,hts,hw⟩
      change Instance (pack (unpackPair s.val)) (pack (unpackPair t.val)) at hst
      change ¬ Instance (pack (unpackPair t.val)) (pack (unpackPair s.val)) at hts
      rw [hpack _ s.property,hpack _ t.property] at hst hts
      exact ⟨t.val,t.property,hst,hts,hw⟩
    · rintro ⟨t,ht,hst,hts,hw⟩
      refine ⟨⟨t,ht⟩,?_,?_,hw⟩
      · change Instance (pack (unpackPair s.val)) (pack (unpackPair t))
        rwa [hpack _ s.property,hpack _ ht]
      · change ¬ Instance (pack (unpackPair t)) (pack (unpackPair s.val))
        rwa [hpack _ ht,hpack _ s.property]
  have hv : retainedFlowWeight R v =
      fun s : ↥T => indexedNormal (fun i => pack (P i)) w s.val := by
    funext s
    rw [indexedNormal_on_extension _ _ T hT,hfix _ s.property]
    unfold retainedFlowWeight normalWeight
    rw [he s]
  have h := contextual_flow_deletion a b R v C c A
  rw [hv] at h
  exact h

/-- CR3 contextual sufficiency: equality of the finite symbolic
normal forms implies equality of actual scalar observations for
every unchanged arbitrary clause context and every selection. -/
theorem contextual_normal_adequacy
    {J : Type u} [Fintype J]
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun j => pack (Q j)) v s)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun j => GroundProbe.flowClause a b (Q j).1 (Q j).2) C))
      (Sum.elim v c) A [] := by
  classical
  let T := representativeSupport (fun i => pack (P i)) ∪
    representativeSupport (fun j => pack (Q j))
  have hP : representativeSupport (fun i => pack (P i)) ⊆ T := Finset.subset_union_left
  have hQ : representativeSupport (fun j => pack (Q j)) ⊆ T := Finset.subset_union_right
  have hpack (s : Term Symbol) (hs : s ∈ T) : pack (unpackPair s) = s := by
    rcases Finset.mem_union.mp hs with hs | hs
    · exact support_packed P s hs
    · exact support_packed Q s hs
  have hfix (s : Term Symbol) (hs : s ∈ T) : representative s = s := by
    rcases Finset.mem_union.mp hs with hs | hs
    · exact representativeSupport_fixed _ s hs
    · exact representativeSupport_fixed _ s hs
  rw [contextual_normal_support a b P w C c A T hP hpack hfix,
    contextual_normal_support a b Q v C c A T hQ hpack hfix]
  congr 1
  funext s
  cases s with
  | inl s => exact h s.val
  | inr _ => rfl

end CommonSupport


/-! ## CR3.H: actual scalar observations and finite focus

The source empty-clause contribution is additive, even for an
arbitrary clause context. We first classify the finite-offset
finiteness observation; other scalar regimes are separate gates.
-/

section Focus
universe u
variable {I J K : Type u} [DecidableEq Symbol]

noncomputable def contextualScalar (a b : Symbol)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) : ℝ≥0∞ :=
  weightedExecution
    (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
    (Sum.elim w c) A []

/-- Source scalars do not interact with any context, and their
total contribution is exactly their extended nonnegative sum. -/
theorem contextualScalar_with_offset {L : Type u}
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop)
    (d : L → ℝ≥0∞) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim
        (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C)
        (QuantitativeCycle.EmptyProgramme L Symbol)))
      (Sum.elim (Sum.elim w c) d) A [] =
      contextualScalar a b P w C c A + ∑' l, d l := by
  have h₁ : ∀ i l, Item.literal l ∈
      Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C i →
      ¬ False := fun _ _ _ => id
  have h₂ : ∀ j l, Item.literal l ∈ QuantitativeCycle.EmptyProgramme L Symbol j →
      ¬ A l.symbol := by
    intro j l h
    cases h
  have hA : (fun z => A z ∨ False) = A := by
    funext z
    exact or_false _
  rw [← hA,QuantitativeCycle.weightedExecution_embed_disjoint_union h₁ h₂,
    QuantitativeCycle.weightedExecution_empty]
  rw [hA]
  rfl

/-- An ordinary one-clause context realizes the reverse probe,
with no multiplicity change: its index sum is bijective to Option I. -/
theorem contextualScalar_reverse_probe
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (s t : Term Symbol) (q : ℝ≥0∞) :
    contextualScalar a b P w
      (fun _ : PUnit.{u+1} => GroundProbe.flowClause b a t s) (fun _ => q)
      (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) =
    weightedExecution (EnrichedObject.embed (QuantitativeCycle.ProbeProgramme a b P s t))
      (fun i => i.elim q w)
      (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) [] := by
  let e : I ⊕ PUnit.{u+1} → Option I := Sum.elim some (fun _ => none)
  have hi : Function.Injective e := by
    intro x y h
    rcases x with i | k <;> rcases y with j | l
    · have h' : some i = some j := h
      exact congrArg Sum.inl (Option.some.inj h')
    · change some i = none at h
      cases h
    · change none = some j at h
      cases h
    · cases k
      cases l
      rfl
  have hs : Function.Surjective e := by
    intro x
    cases x with
    | none => exact ⟨Sum.inr PUnit.unit,rfl⟩
    | some i => exact ⟨Sum.inl i,rfl⟩
  let F : I ⊕ PUnit.{u+1} → Clause Symbol :=
    Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2)
      (fun _ => GroundProbe.flowClause b a t s)
  let G := QuantitativeCycle.ProbeProgramme a b P s t
  let W : Option I → ℝ≥0∞ := fun i => i.elim q w
  have he : ∀ x, G (e x) = F x := by intro x; cases x <;> rfl
  have hw : W ∘ e = Sum.elim w (fun _ : PUnit.{u+1} => q) := by
    funext x
    cases x <;> rfl
  have hz : ∀ x ∉ Set.range e, W x = 0 :=
    fun x hx => False.elim (hx (hs x))
  have h := scalar_weightedExecution_zero_extension e F G
    (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) he hi W hz
  rw [hw] at h
  exact h

/-- Finiteness of an actual reverse-probe test with finite scalar
offset depends only on the matching coefficient sum. -/
theorem offsetProbeFinite_contextual
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (c : K → ℝ≥0∞) (s t : Term Symbol) (q : ℚ) :
    OffsetProbeFinite a b P w c s t q ↔
      contextualScalar a b P w
        (fun _ : PUnit.{u+1} => GroundProbe.flowClause b a t s)
        (fun _ => ENNReal.ofReal (q : ℝ))
        (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) + (∑' k, c k) < ∞ := by
  unfold OffsetProbeFinite
  have h₁ : ∀ i l, Item.literal l ∈ QuantitativeCycle.ProbeProgramme a b P s t i →
      ¬ False := fun _ _ _ => id
  have h₂ : ∀ j l, Item.literal l ∈ QuantitativeCycle.EmptyProgramme K Symbol j →
      ¬ TranscendentalSyntax.QuantitativeCycle.probeSelection a b l.symbol := by
    intro j l h
    cases h
  rw [QuantitativeCycle.weightedExecution_embed_disjoint_union h₁ h₂,
    QuantitativeCycle.weightedExecution_empty,contextualScalar_reverse_probe]

/-- First focus classification: for finite offsets, all arbitrary
contextual finiteness tests agree iff the canonical normal forms
agree. Tests may have infinite support and arbitrary clause arity.
The empty-clause offsets are the actual scalar contributions by
contextualScalar_with_offset. -/
theorem finite_focus_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (p q : ℝ≥0∞) (hp : p < ∞) (hq : q < ∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p < ∞ ↔
       contextualScalar a b Q v C c A + q < ∞)) ↔
    (∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun j => pack (Q j)) v s) := by
  constructor
  · intro h
    let cp : PUnit.{u+1} → ℝ≥0∞ := fun _ => p
    let cq : PUnit.{u+1} → ℝ≥0∞ := fun _ => q
    have hcp : (∑' k, cp k) = p := by rw [tsum_fintype]; simp [cp]
    have hcq : (∑' k, cq k) = q := by rw [tsum_fintype]; simp [cq]
    apply (offset_probe_normal_iff fresh hne P Q w v cp cq
      (by rwa [hcp]) (by rwa [hcq])).mp
    intro s t _ _ r _
    rw [offsetProbeFinite_contextual,offsetProbeFinite_contextual,hcp,hcq]
    exact h PUnit
      (fun _ => GroundProbe.flowClause b a t s)
      (fun _ => ENNReal.ofReal (r : ℝ))
      (TranscendentalSyntax.QuantitativeCycle.probeSelection a b)
  · intro h K C c A
    have he := contextual_normal_adequacy a b P Q w v h C c A
    unfold contextualScalar
    rw [he,ENNReal.add_lt_top,ENNReal.add_lt_top]
    exact and_congr_right (fun _ => iff_of_true hp hq)


/-- The no-selection forward family has no scalar interaction:
its nonempty clauses have occurrences, but no link is selectable. -/
theorem forward_scalar_false (a b : Symbol) (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) :
    weightedExecution
      (EnrichedObject.embed (fun i => GroundProbe.flowClause a b (P i).1 (P i).2))
      w (fun _ => False) [] = 0 := by
  let F : I → Clause Symbol := fun i => GroundProbe.flowClause a b (P i).1 (P i).2
  change (∑' c : ScalarClass F (fun _ => False),
    groupoidWeight w (scalarRep F _ c)) = 0
  apply ENNReal.tsum_eq_zero.2
  intro c
  let δ := scalarRep F (fun _ => False) c
  have ha := EnrichedObject.accepted_embed.mp
    (EnrichedExecution.rep_accepted (EnrichedObject.embed F) (fun _ => False) c.val)
  have hr := EnrichedObject.residual_embed_values (P := F) δ
  rw [scalarRep_nil F (fun _ => False) c] at hr
  have hn : δ.resolvent F = [] := by simpa [LabelledClause.values] using hr.symm
  have hlinks : δ.links = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨x,y,_,_,hf,_⟩ := ha.admissible.complementary l hl
    exact hf
  have hlen : 0 < δ.instances.length := List.length_pos_iff.mpr ha.admissible.nonempty
  let i := δ.instances[0]
  have hi : δ.instances[0]? = some i := List.getElem?_eq_getElem hlen
  have ho : (⟨0,0⟩ : Occurrence) ∈ δ.occurrences F := by
    apply Interaction.mem_occurrences_of_item_eq_some
    apply Interaction.item_eq_some.mpr
    exact ⟨i,hi,rfl⟩
  have hh := resolvent_nil_iff_all_linked.mp hn _ ho
  simp [Interaction.endpoints,hlinks] at hh

/-- An arbitrary scalar-only test is realized by a single empty
clause. This separates source scalar regimes. -/
theorem contextualScalar_scalar_test (a b : Symbol)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) (d : ℝ≥0∞) :
    contextualScalar a b P w
      (QuantitativeCycle.EmptyProgramme PUnit.{u+1} Symbol) (fun _ => d)
      (fun _ => False) = d := by
  unfold contextualScalar
  have h₁ : ∀ i l, Item.literal l ∈ GroundProbe.flowClause a b (P i).1 (P i).2 →
      ¬ False := fun _ _ _ => id
  have h₂ : ∀ j l, Item.literal l ∈ QuantitativeCycle.EmptyProgramme PUnit.{u+1} Symbol j →
      ¬ False := fun _ _ _ => id
  have hA : (fun _ : Symbol => False ∨ False) = (fun _ => False) := by
    funext z
    exact or_false _
  rw [← hA,QuantitativeCycle.weightedExecution_embed_disjoint_union h₁ h₂,
    forward_scalar_false,QuantitativeCycle.weightedExecution_empty,zero_add,tsum_fintype]
  simp

/-- Append a scalar-only test to an arbitrary context, respecting
the actual sum-indexed source family and groupoid weights. -/
theorem contextualScalar_supplement
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) (d : ℝ≥0∞) :
    contextualScalar a b P w
      (Sum.elim C (QuantitativeCycle.EmptyProgramme PUnit.{u+1} Symbol))
      (Sum.elim c (fun _ => d)) A =
      contextualScalar a b P w C c A + d := by
  let D := QuantitativeCycle.EmptyProgramme PUnit.{u+1} Symbol
  let F : I → Clause Symbol := fun i => GroundProbe.flowClause a b (P i).1 (P i).2
  let e : (I ⊕ K) ⊕ PUnit.{u+1} ≃ I ⊕ (K ⊕ PUnit.{u+1}) := Equiv.sumAssoc _ _ _
  let V : I ⊕ (K ⊕ PUnit.{u+1}) → ℝ≥0∞ := Sum.elim w (Sum.elim c (fun _ => d))
  have he : ∀ x, Sum.elim F (Sum.elim C D) (e x) = Sum.elim (Sum.elim F C) D x := by
    rintro ((i | k) | l) <;> rfl
  have hv : V ∘ e = Sum.elim (Sum.elim w c) (fun _ => d) := by
    funext x
    rcases x with (i | k) | l <;> rfl
  have hz : ∀ x ∉ Set.range e, V x = 0 := fun x hx => False.elim (hx (e.surjective x))
  have h := scalar_weightedExecution_zero_extension e
    (Sum.elim (Sum.elim F C) D) (Sum.elim F (Sum.elim C D)) A he e.injective V hz
  rw [hv,contextualScalar_with_offset a b P w C c A] at h
  rw [tsum_fintype] at h
  simpa [contextualScalar,F,D,V] using h.symm

/-- Finiteness classification including the saturated infinite
source offset. -/
theorem finite_focus_all_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p < ∞ ↔
       contextualScalar a b Q v C c A + q < ∞)) ↔
    (p = ∞ ∧ q = ∞) ∨ (p < ∞ ∧ q < ∞ ∧
      ∀ s, indexedNormal (fun i => pack (P i)) w s =
        indexedNormal (fun j => pack (Q j)) v s) := by
  constructor
  · intro h
    have hfin : p < ∞ ↔ q < ∞ := by
      have ht := h PUnit (QuantitativeCycle.EmptyProgramme PUnit Symbol)
        (fun _ => 0) (fun _ => False)
      rw [contextualScalar_scalar_test,contextualScalar_scalar_test,zero_add,zero_add] at ht
      exact ht
    by_cases hp : p = ∞
    · left
      refine ⟨hp,?_⟩
      by_contra hq
      exact (not_lt_of_ge (le_of_eq hp.symm)) (hfin.mpr (lt_top_iff_ne_top.mpr hq))
    · right
      have hp' := lt_top_iff_ne_top.mpr hp
      have hq' := hfin.mp hp'
      exact ⟨hp',hq',(finite_focus_iff fresh hne P Q w v p q hp' hq').mp h⟩
  · rintro (⟨rfl,rfl⟩ | ⟨hp,hq,h⟩)
    · intro K C c A
      simp
    · exact (finite_focus_iff fresh hne P Q w v p q hp hq).mpr h

/-- GoI tests are strictly positive finite scalar measurements.
A unit scalar supplement makes positivity automatic, reducing
necessity of the quantitative invariant to the finiteness focus. -/
theorem goi_focus_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      ((0 < contextualScalar a b P w C c A + p ∧ contextualScalar a b P w C c A + p < ∞) ↔
       (0 < contextualScalar a b Q v C c A + q ∧ contextualScalar a b Q v C c A + q < ∞))) ↔
    (p = ∞ ∧ q = ∞) ∨ (p < ∞ ∧ q < ∞ ∧ (p = 0 ↔ q = 0) ∧
      ∀ s, indexedNormal (fun i => pack (P i)) w s =
        indexedNormal (fun j => pack (Q j)) v s) := by
  constructor
  · intro h
    have hf : ∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
        (contextualScalar a b P w C c A + p < ∞ ↔
         contextualScalar a b Q v C c A + q < ∞) := by
      intro K C c A
      have ht := h (K ⊕ PUnit.{u+1})
        (Sum.elim C (QuantitativeCycle.EmptyProgramme PUnit Symbol))
        (Sum.elim c (fun _ => 1)) A
      rw [contextualScalar_supplement,contextualScalar_supplement] at ht
      have hpos (x y : ℝ≥0∞) : 0 < x + 1 + y :=
        pos_iff_ne_zero.mpr (by simp [add_eq_zero])
      simp only [hpos,true_and,ENNReal.add_lt_top,ENNReal.one_lt_top,and_true] at ht ⊢
      exact ht
    rcases (finite_focus_all_iff fresh hne P Q w v p q).mp hf with htop | ⟨hp,hq,hn⟩
    · exact Or.inl htop
    · right
      refine ⟨hp,hq,?_,hn⟩
      have ht := h PUnit (QuantitativeCycle.EmptyProgramme PUnit Symbol)
        (fun _ => 0) (fun _ => False)
      rw [contextualScalar_scalar_test,contextualScalar_scalar_test,zero_add,zero_add] at ht
      simp only [hp,hq,and_true] at ht
      simpa only [pos_iff_ne_zero,not_iff_not] using ht
  · rintro (⟨rfl,rfl⟩ | ⟨hp,hq,hz,hn⟩)
    · intro K C c A
      simp
    · intro K C c A
      have he := contextual_normal_adequacy a b P Q w v hn C c A
      unfold contextualScalar
      rw [he]
      have hzero (x y : ℝ≥0∞) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
        constructor
        · intro h
          exact ⟨le_antisymm (h ▸ le_self_add) zero_le,
            le_antisymm (h ▸ le_add_self) zero_le⟩
        · rintro ⟨rfl,rfl⟩
          simp
      simp only [ENNReal.add_lt_top,hp,hq,and_true,pos_iff_ne_zero]
      exact and_congr (not_congr ((hzero _ _).trans
        ((and_congr_right fun _ => hz).trans (hzero _ _).symm))) Iff.rfl


/-- Strict increase of the cycle measurement from any subcritical
argument, including comparison with an infinite argument. -/
theorem logSeries_strict_below_one {x y : ℝ≥0∞}
    (hx : x < 1) (hxy : x < y) :
    QuantitativeCycle.logSeries x < QuantitativeCycle.logSeries y := by
  have hf := (QuantitativeCycle.logSeries_finite_iff x).mpr hx
  unfold QuantitativeCycle.logSeries at hf ⊢
  apply ENNReal.tsum_lt_tsum (i := 0) hf.ne
    (fun n => ENNReal.div_le_div_right (pow_le_pow_left' hxy.le _) _)
  simpa using hxy

/-- Every positive finite scalar budget has a positive subcritical
log-series argument attaining it. -/
theorem logSeries_attains {r : ℝ≥0∞} (hr : 0 < r) (hf : r < ∞) :
    ∃ z : ℝ≥0∞, 0 < z ∧ z < 1 ∧ QuantitativeCycle.logSeries z = r := by
  have hreal : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hf.ne
  let z := ENNReal.ofReal (1 - Real.exp (-r.toReal))
  have hexp : Real.exp (-r.toReal) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < 1 - Real.exp (-r.toReal) := sub_pos.mpr hexp
  have hz : z < 1 := ENNReal.ofReal_lt_one.mpr (by
    have h := Real.exp_pos (-r.toReal)
    linarith)
  refine ⟨z,ENNReal.ofReal_pos.mpr hpos,hz,?_⟩
  rw [QuantitativeCycle.logSeries_lt_one hz]
  change ENNReal.ofReal (-Real.log (1 - (ENNReal.ofReal
    (1 - Real.exp (-r.toReal))).toReal)) = r
  rw [ENNReal.toReal_ofReal hpos.le]
  have he : 1 - (1 - Real.exp (-r.toReal)) = Real.exp (-r.toReal) := by ring
  rw [he,Real.log_exp,neg_neg,ENNReal.ofReal_toReal hf.ne]

/-- Different matching coefficients are separated below saturation
by a finite positive probe weight and a nonnegative scalar
supplement. The supplement need not be rational. -/
theorem unit_probe_separates {p x y : ℝ≥0∞} (hp : p < 1) (hxy : x < y) :
    ∃ q d : ℝ≥0∞, 0 < q ∧ q < ∞ ∧
      QuantitativeCycle.logSeries (q*x) + d + p = 1 ∧
      QuantitativeCycle.logSeries (q*y) + d + p ≠ 1 := by
  have hx : x < ∞ := hxy.trans_le le_top
  have hr : 0 < 1 - p := tsub_pos_of_lt hp
  have hrf : 1 - p < ∞ := (tsub_le_self : 1 - p ≤ 1).trans_lt ENNReal.one_lt_top
  obtain ⟨z,hz,hz1,he⟩ := logSeries_attains hr hrf
  let q := z / (x+1)
  have hxn : x+1 ≠ 0 := by simp
  have hxf : x+1 ≠ ∞ := (ENNReal.add_lt_top.mpr ⟨hx,ENNReal.one_lt_top⟩).ne
  have hq : 0 < q := ENNReal.div_pos hz.ne' hxf
  have hqf : q < ∞ := ENNReal.div_lt_top (hz1.trans ENNReal.one_lt_top).ne hxn
  have hsmall : q*x < z := by
    calc q*x < q*(x+1) := ENNReal.mul_lt_mul_right hq.ne' hqf.ne
          (by simpa using ENNReal.add_lt_add_left hx.ne zero_lt_one)
      _ = z := ENNReal.div_mul_cancel hxn hxf
  have hlt := logSeries_strict_below_one (hsmall.trans hz1) hsmall
  rw [he] at hlt
  have hbudget : QuantitativeCycle.logSeries (q*x) + p < 1 :=
    calc
      _ < (1-p)+p := ENNReal.add_lt_add_right (ne_top_of_lt (hp.trans ENNReal.one_lt_top)) hlt
      _ = 1 := tsub_add_cancel_of_le hp.le
  let d := 1 - (QuantitativeCycle.logSeries (q*x) + p)
  have hd : d + (QuantitativeCycle.logSeries (q*x) + p) = 1 :=
    tsub_add_cancel_of_le hbudget.le
  have heq : QuantitativeCycle.logSeries (q*x) + d + p = 1 := by
    simpa only [add_assoc,add_left_comm,add_comm] using hd
  have hstrict := logSeries_strict_below_one (hsmall.trans hz1)
    (ENNReal.mul_lt_mul_right hq.ne' hqf.ne hxy)
  have hdf : d ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hpf : p ≠ ∞ := ne_top_of_lt (hp.trans ENNReal.one_lt_top)
  refine ⟨q,d,hq,hqf,heq,?_⟩
  have h := ENNReal.add_lt_add_right hpf (ENNReal.add_lt_add_right hdf hstrict)
  rw [heq] at h
  exact ne_of_gt h

/-- Scalar-only tests recover the exact source offset unless both
programmes are above unit saturation. -/
theorem unit_focus_offsets
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞)
    (h : ∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p = 1 ↔
       contextualScalar a b Q v C c A + q = 1)) :
    (1 < p ∧ 1 < q) ∨ (p = q ∧ p ≤ 1) := by
  have ht (d : ℝ≥0∞) : d+p = 1 ↔ d+q = 1 := by
    have H := h PUnit (QuantitativeCycle.EmptyProgramme PUnit Symbol)
      (fun _ => d) (fun _ => False)
    rw [contextualScalar_scalar_test,contextualScalar_scalar_test] at H
    exact H
  by_cases hp : p ≤ 1
  · right
    have he : (1-p)+p = 1 := tsub_add_cancel_of_le hp
    have he' := (ht (1-p)).mp he
    have hf : 1-p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    exact ⟨(ENNReal.add_right_inj hf).mp (he.trans he'.symm),hp⟩
  · left
    refine ⟨lt_of_not_ge hp,?_⟩
    by_contra hn
    have hq : q ≤ 1 := le_of_not_gt hn
    have he : (1-q)+q = 1 := tsub_add_cancel_of_le hq
    have he' := (ht (1-q)).mpr he
    exact hp (he' ▸ le_add_self)

/-- At common offsets strictly below one, equality of all unit
tests recovers all matching coefficients and hence the existing
canonical normal form. -/
theorem unit_focus_below_one_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p : ℝ≥0∞) (hp : p < 1) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p = 1 ↔
       contextualScalar a b Q v C c A + p = 1)) ↔
    (∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun j => pack (Q j)) v s) := by
  classical
  constructor
  · intro h
    apply (indexed_normal_iff fresh _ _ w v).mp
    intro z hz
    cases z with
    | var n =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | symbol z =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | pair s t =>
      have hg := (pack_ground s t).mp hz
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching P s t) :=
        Fintype.ofFinite _
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching Q s t) :=
        Fintype.ofFinite _
      rw [indexedZeta_pair,indexedZeta_pair]
      let x := ∑ i : TranscendentalSyntax.QuantitativeCycle.Matching P s t, w i.val
      let y := ∑ j : TranscendentalSyntax.QuantitativeCycle.Matching Q s t, v j.val
      have H (q d : ℝ≥0∞) :
          (QuantitativeCycle.logSeries (q*x) + d + p = 1 ↔
           QuantitativeCycle.logSeries (q*y) + d + p = 1) := by
        let C : PUnit.{u+1} → Clause Symbol := fun _ => GroundProbe.flowClause b a t s
        let A := TranscendentalSyntax.QuantitativeCycle.probeSelection a b
        have ht := h (PUnit.{u+1} ⊕ PUnit.{u+1})
          (Sum.elim C (QuantitativeCycle.EmptyProgramme PUnit Symbol))
          (Sum.elim (fun _ => q) (fun _ => d)) A
        rw [contextualScalar_supplement,contextualScalar_supplement] at ht
        unfold C A at ht
        rw [contextualScalar_reverse_probe,contextualScalar_reverse_probe,
          QuantitativeCycle.weightedExecution_probe_scalar,
          QuantitativeCycle.weightedExecution_probe_scalar,
          QuantitativeCycle.scalarSum_eq_series hne hg.1 hg.2,
          QuantitativeCycle.scalarSum_eq_series hne hg.1 hg.2] at ht
        exact ht
      rcases lt_trichotomy x y with hxy | he | hyx
      · obtain ⟨q,d,_,_,h₁,h₂⟩ := unit_probe_separates hp hxy
        exact False.elim (h₂ ((H q d).mp h₁))
      · exact he
      · obtain ⟨q,d,_,_,h₁,h₂⟩ := unit_probe_separates hp hyx
        exact False.elim (h₂ ((H q d).mpr h₁))
  · intro h K C c A
    unfold contextualScalar
    rw [contextual_normal_adequacy a b P Q w v h C c A]


/-! ## Unit saturation via support inflation

Replace every nonzero forward weight by infinity, leaving the
context unchanged. This preserves exactly the zero measurement
predicate. The inflated ground zeta transform records only support,
so the existing quantitative adequacy theorem can be reused.
-/

noncomputable def supportInflate (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = 0 then 0 else ∞

theorem supportInflate_zero_iff (x : ℝ≥0∞) :
    supportInflate x = 0 ↔ x = 0 := by
  by_cases h : x = 0 <;> simp [supportInflate,h]

/-- The zero observation only depends on which individual source
weights are zero. Infinite values cause no exception. -/
theorem scalar_zero_of_weight_support
    {H : Type u} (F : H → Clause Symbol) (w v : H → ℝ≥0∞)
    (h : ∀ i, w i = 0 ↔ v i = 0) (A : Symbol → Prop) :
    weightedExecution (EnrichedObject.embed F) w A [] = 0 ↔
      weightedExecution (EnrichedObject.embed F) v A [] = 0 := by
  change (∑' k : ScalarClass F A, groupoidWeight w (scalarRep F A k)) = 0 ↔
    (∑' k : ScalarClass F A, groupoidWeight v (scalarRep F A k)) = 0
  rw [ENNReal.tsum_eq_zero,ENNReal.tsum_eq_zero]
  apply forall_congr'
  intro k
  let δ := scalarRep F A k
  have hprod : interactionWeight w δ ≠ 0 ↔ interactionWeight v δ ≠ 0 := by
    unfold interactionWeight
    rw [list_weight_ne_zero,list_weight_ne_zero]
    exact forall_congr' fun i => forall_congr' fun _ => not_congr (h i)
  change groupoidWeight w δ = 0 ↔ groupoidWeight v δ = 0
  apply not_iff_not.mp
  change groupoidWeight w δ ≠ 0 ↔ groupoidWeight v δ ≠ 0
  unfold groupoidWeight
  exact ENNReal.div_ne_zero.trans
    ((and_congr hprod Iff.rfl).trans ENNReal.div_ne_zero.symm)

omit [DecidableEq Symbol] in
theorem indexedZeta_inflate [Fintype I] (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) :
    indexedZeta P (supportInflate ∘ w) s = supportInflate (indexedZeta P w s) := by
  classical
  unfold indexedZeta
  let F := Finset.univ.filter (fun i => Instance s (P i))
  change (∑ i ∈ F, supportInflate (w i)) = supportInflate (∑ i ∈ F,w i)
  by_cases h : (∑ i ∈ F,w i) = 0
  · rw [h]
    have hz : ∀ i ∈ F, w i = 0 := by
      intro i hi
      have hl : w i ≤ ∑ j ∈ F,w j := Finset.single_le_sum (fun j _ => zero_le) hi
      rw [h] at hl
      exact le_antisymm hl zero_le
    have H : (∑ i ∈ F,supportInflate (w i)) = 0 :=
      Finset.sum_eq_zero fun i hi => (supportInflate_zero_iff _).mpr (hz i hi)
    rw [H]
    simp [supportInflate]
  · have he : ∃ i ∈ F, w i ≠ 0 := by
      by_contra hn
      apply h
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hwi
      exact hn ⟨i,hi,hwi⟩
    obtain ⟨i,hi,hwi⟩ := he
    rw [show supportInflate (∑ i ∈ F,w i) = ∞ from by simp [supportInflate,h]]
    exact ENNReal.sum_eq_top.mpr ⟨i,hi,by simp [supportInflate,hwi]⟩

/-- Qualitative ground support determines whether the actual
contextual scalar is zero, even for arbitrary clause contexts. -/
theorem contextual_zero_of_ground_support [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol)
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, GroundTerm s →
      (indexedZeta (fun i => pack (P i)) w s = 0 ↔
       indexedZeta (fun j => pack (Q j)) v s = 0))
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) :
    contextualScalar a b P w C c A = 0 ↔ contextualScalar a b Q v C c A = 0 := by
  have hn : ∀ s, indexedNormal (fun i => pack (P i)) (supportInflate ∘ w) s =
      indexedNormal (fun j => pack (Q j)) (supportInflate ∘ v) s := by
    apply (indexed_normal_iff fresh _ _ _ _).mp
    intro s hs
    rw [indexedZeta_inflate,indexedZeta_inflate]
    by_cases hz : indexedZeta (fun i => pack (P i)) w s = 0
    · have hz' := (h s hs).mp hz
      simp [supportInflate,hz,hz']
    · have hz' : indexedZeta (fun j => pack (Q j)) v s ≠ 0 := fun he => hz ((h s hs).mpr he)
      simp [supportInflate,hz,hz']
  have he := contextual_normal_adequacy a b P Q (supportInflate ∘ w)
    (supportInflate ∘ v) hn C c A
  unfold contextualScalar
  have hP := scalar_zero_of_weight_support
    (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C)
    (Sum.elim w c) (Sum.elim (supportInflate ∘ w) c) (by
      intro i
      cases i with
      | inl i => exact (supportInflate_zero_iff (w i)).symm
      | inr k => rfl) A
  have hQ := scalar_zero_of_weight_support
    (Sum.elim (fun j => GroundProbe.flowClause a b (Q j).1 (Q j).2) C)
    (Sum.elim v c) (Sum.elim (supportInflate ∘ v) c) (by
      intro j
      cases j with
      | inl j => exact (supportInflate_zero_iff (v j)).symm
      | inr k => rfl) A
  rw [he] at hP
  exact hP.trans hQ.symm

theorem logSeries_zero_iff (x : ℝ≥0∞) :
    QuantitativeCycle.logSeries x = 0 ↔ x = 0 := by
  unfold QuantitativeCycle.logSeries
  constructor
  · intro h
    have H := (ENNReal.tsum_eq_zero.mp h) 0
    simpa using H
  · rintro rfl
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    simp

theorem add_one_eq_one_iff (x : ℝ≥0∞) : x + 1 = 1 ↔ x = 0 := by
  simpa only [zero_add] using
    (ENNReal.add_left_inj (a := (1 : ℝ≥0∞)) (b := x) (c := 0) ENNReal.one_ne_top)

/-- At source offset exactly one, the complete observational
invariant is qualitative ground support, not the weighted normal
form. Necessity uses a unit-weight reverse probe. -/
theorem unit_focus_at_one_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + 1 = 1 ↔
       contextualScalar a b Q v C c A + 1 = 1)) ↔
    (∀ s, GroundTerm s →
      (indexedZeta (fun i => pack (P i)) w s = 0 ↔
       indexedZeta (fun j => pack (Q j)) v s = 0)) := by
  classical
  constructor
  · intro h z hz
    cases z with
    | var n =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | symbol z =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | pair s t =>
      have hg := (pack_ground s t).mp hz
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching P s t) :=
        Fintype.ofFinite _
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching Q s t) :=
        Fintype.ofFinite _
      have ht := h PUnit (fun _ => GroundProbe.flowClause b a t s)
        (fun _ => 1) (TranscendentalSyntax.QuantitativeCycle.probeSelection a b)
      rw [contextualScalar_reverse_probe,contextualScalar_reverse_probe,
        QuantitativeCycle.weightedExecution_probe_scalar,
        QuantitativeCycle.weightedExecution_probe_scalar,
        QuantitativeCycle.scalarSum_eq_series hne hg.1 hg.2,
        QuantitativeCycle.scalarSum_eq_series hne hg.1 hg.2] at ht
      simp only [one_mul,add_one_eq_one_iff,logSeries_zero_iff] at ht
      rw [indexedZeta_pair,indexedZeta_pair]
      exact ht
  · intro h K C c A
    rw [add_one_eq_one_iff,add_one_eq_one_iff]
    exact contextual_zero_of_ground_support fresh a b P Q w v h C c A


/-- Complete exact-unit classification, including both saturation
and collapse. The support observation at one is the vanishing
predicate of the ground pair coefficients. -/
theorem unit_focus_all_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p = 1 ↔
       contextualScalar a b Q v C c A + q = 1)) ↔
    (1 < p ∧ 1 < q) ∨
    (p = q ∧ p < 1 ∧ ∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun j => pack (Q j)) v s) ∨
    (p = 1 ∧ q = 1 ∧ ∀ s, GroundTerm s →
      (indexedZeta (fun i => pack (P i)) w s = 0 ↔
       indexedZeta (fun j => pack (Q j)) v s = 0)) := by
  constructor
  · intro h
    rcases unit_focus_offsets a b P Q w v p q h with ht | ⟨he,hp⟩
    · exact Or.inl ht
    · subst q
      rcases lt_or_eq_of_le hp with hlt | he
      · exact Or.inr (Or.inl ⟨rfl,hlt,
          (unit_focus_below_one_iff fresh hne P Q w v p hlt).mp h⟩)
      · subst p
        exact Or.inr (Or.inr ⟨rfl,rfl,(unit_focus_at_one_iff fresh hne P Q w v).mp h⟩)
  · rintro (⟨hp,hq⟩ | ⟨rfl,hp,h⟩ | ⟨rfl,rfl,h⟩)
    · intro K C c A
      constructor
      · intro he
        exact False.elim ((not_le_of_gt hp) (he ▸ le_add_self))
      · intro he
        exact False.elim ((not_le_of_gt hq) (he ▸ le_add_self))
    · exact (unit_focus_below_one_iff fresh hne P Q w v p hp).mpr h
    · exact (unit_focus_at_one_iff fresh hne P Q w v).mpr h

end Focus


/-! ## CR3.L: intrinsic finite-presentation rank

Rank uses the maximum of a variant-invariant resource measure.
The nonzero canonical representatives are necessary in every
equivalent finite presentation and suffice to present the same
ground coefficient function.
-/
section IntrinsicRank
universe u u'
variable {I : Type u} {J : Type u'} [Fintype I] [Fintype J]

noncomputable def normalSupport (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    Finset (Term Symbol) := by
  classical
  exact (representativeSupport P).filter (fun s => indexedNormal P w s ≠ 0)

theorem mem_normalSupport (P : I → Term Symbol) (w : I → ℝ≥0∞) (s : Term Symbol) :
    s ∈ normalSupport P w ↔ s ∈ representativeSupport P ∧ indexedNormal P w s ≠ 0 := by
  classical
  unfold normalSupport
  exact Finset.mem_filter

/-- Rank of a flat indexed presentation, including every listed
pattern. The normal support removes zero entries before measuring. -/
noncomputable def presentationRank (measure : Term Symbol → Nat) (P : I → Term Symbol) : Nat :=
  Finset.univ.sup (fun i => measure (P i))

noncomputable def normalRank (measure : Term Symbol → Nat) (P : I → Term Symbol)
    (w : I → ℝ≥0∞) : Nat :=
  (normalSupport P w).sup measure

/-- Every retained variant must occur in any presentation with
the same canonical coefficient function. -/
theorem normal_variant_required
    (P : I → Term Symbol) (Q : J → Term Symbol) (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, indexedNormal P w s = indexedNormal Q v s)
    {s : Term Symbol} (hs : s ∈ normalSupport P w) :
    ∃ j, Variant s (Q j) := by
  have hn := (mem_normalSupport P w s).mp hs
  have hmem : representative s ∈ representativeSupport Q := by
    by_contra hm
    exact hn.2 ((h s).trans (indexedNormal_absent Q v s hm))
  obtain ⟨j,hj⟩ := representativeSupport_witness Q _ hmem
  exact ⟨j,(representative_eq_iff _ _).mp hj.symm⟩

theorem normalRank_minimal
    (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (Q : J → Term Symbol) (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, indexedNormal P w s = indexedNormal Q v s) :
    normalRank measure P w ≤ presentationRank measure Q := by
  apply Finset.sup_le
  intro s hs
  obtain ⟨j,hj⟩ := normal_variant_required P Q w v h hs
  rw [hinv s (Q j) hj]
  exact Finset.le_sup (f := fun j => measure (Q j)) (Finset.mem_univ j)

/-- Select an original source pattern rather than renaming it.
This preserves any pointwise source-side restriction, including
balanced linearity, without an extra invariance assumption. -/
noncomputable def normalSource (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : ↥(normalSupport P w)) : I :=
  Classical.choose (representativeSupport_witness P s.val
    ((mem_normalSupport P w s.val).mp s.property).1)

theorem normalSource_rep (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : ↥(normalSupport P w)) :
    representative (P (normalSource P w s)) = s.val :=
  Classical.choose_spec (representativeSupport_witness P s.val
    ((mem_normalSupport P w s.val).mp s.property).1)

theorem normalSource_variant (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : ↥(normalSupport P w)) :
    Variant (P (normalSource P w s)) s.val := by
  apply (representative_eq_iff _ _).mp
  rw [normalSource_rep,representativeSupport_fixed P s.val
    ((mem_normalSupport P w s.val).mp s.property).1]

/-- The nonzero normal support itself presents the same zeta
function, not merely the same ground zero predicate. -/
theorem indexedZeta_normalSupport (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (x : Term Symbol) :
    indexedZeta (fun s : ↥(normalSupport P w) => P (normalSource P w s))
      (fun s => indexedNormal P w s.val) x = indexedZeta P w x := by
  classical
  let T := representativeSupport P
  let S := normalSupport P w
  let a := aggregate P w
  have hf (s : Term Symbol) (hs : s ∈ T) :
      indexedNormal P w s = normalWeight T a s := by
    unfold indexedNormal
    rw [representativeSupport_fixed P s hs]
  have hsub : S.filter (fun s => Instance x s) ⊆ T.filter (fun s => Instance x s) := by
    intro s hs
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨((mem_normalSupport P w s).mp hs).1,hi⟩
  calc
    _ = ∑ s ∈ S.filter (fun s => Instance x s), indexedNormal P w s := by
      unfold indexedZeta
      apply Finset.sum_bij (fun s _ => s.val)
      · intro s hs
        exact Finset.mem_filter.mpr ⟨s.property,
          (Finset.mem_filter.mp hs).2.trans (normalSource_variant P w s).1⟩
      · intro s _ t _ he
        exact Subtype.ext he
      · intro s hs
        obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hs
        let t : ↥S := ⟨s,hs⟩
        exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hi.trans (normalSource_variant P w t).2⟩,rfl⟩
      · intro s _
        rfl
    _ = ∑ s ∈ T.filter (fun s => Instance x s), indexedNormal P w s := by
      apply Finset.sum_subset hsub
      intro s hs hn
      have ht := Finset.mem_filter.mp hs
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨(mem_normalSupport P w s).mpr ⟨ht.1,hne⟩,ht.2⟩)
    _ = zeta T (normalWeight T a) x := by
      unfold zeta
      apply Finset.sum_congr rfl
      intro s hs
      exact hf s (Finset.mem_filter.mp hs).1
    _ = zeta T a x := normal_zeta T a x
    _ = _ := zeta_aggregate P w T (mem_representativeSupport P) x

/-- Attainment with original-source representatives and the
optimal maximum variant-invariant resource measure. -/
theorem normalRank_attained
    (fresh : FreshSupply Symbol) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    let Q := fun s : ↥(normalSupport P w) => P (normalSource P w s)
    let v := fun s : ↥(normalSupport P w) => indexedNormal P w s.val
    (∀ s, indexedNormal P w s = indexedNormal Q v s) ∧
      presentationRank measure Q = normalRank measure P w := by
  classical
  dsimp
  have h := (indexed_normal_iff fresh P
    (fun s : ↥(normalSupport P w) => P (normalSource P w s)) w
    (fun s => indexedNormal P w s.val)).mp
    (fun x _ => (indexedZeta_normalSupport P w x).symm)
  refine ⟨h,le_antisymm ?_ (normalRank_minimal measure hinv _ _ _ _ h)⟩
  apply Finset.sup_le
  intro s _
  rw [hinv _ _ (normalSource_variant P w s)]
  exact Finset.le_sup (f := measure) s.property


/-- At unit saturation, measure the nonzero normal support of the
inflated family. This removes every strict positive subsumer's
instances, regardless of their original finite coefficients. -/
noncomputable def supportRank (measure : Term Symbol → Nat) (P : I → Term Symbol)
    (w : I → ℝ≥0∞) : Nat :=
  normalRank measure P (supportInflate ∘ w)

theorem supportRank_minimal
    (fresh : FreshSupply Symbol) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (Q : J → Term Symbol) (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, GroundTerm s → (indexedZeta P w s = 0 ↔ indexedZeta Q v s = 0)) :
    supportRank measure P w ≤ presentationRank measure Q := by
  unfold supportRank
  apply normalRank_minimal measure hinv P Q (supportInflate ∘ w) (supportInflate ∘ v)
  apply (indexed_normal_iff fresh _ _ _ _).mp
  intro s hs
  rw [indexedZeta_inflate,indexedZeta_inflate]
  by_cases hz : indexedZeta P w s = 0
  · have hz' := (h s hs).mp hz
    simp [supportInflate,hz,hz']
  · have hz' : indexedZeta Q v s ≠ 0 := fun he => hz ((h s hs).mpr he)
    simp [supportInflate,hz,hz']

/-- The saturated rank is attained by a subfamily of original
patterns, with extended nonnegative coefficients. -/
theorem supportRank_attained
    (fresh : FreshSupply Symbol) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    let a := supportInflate ∘ w
    let Q := fun s : ↥(normalSupport P a) => P (normalSource P a s)
    let v := fun s : ↥(normalSupport P a) => indexedNormal P a s.val
    (∀ s, GroundTerm s → (indexedZeta P w s = 0 ↔ indexedZeta Q v s = 0)) ∧
      presentationRank measure Q = supportRank measure P w := by
  classical
  let a := supportInflate ∘ w
  let Q := fun s : ↥(normalSupport P a) => P (normalSource P a s)
  let v := fun s : ↥(normalSupport P a) => indexedNormal P a s.val
  obtain ⟨_,hr⟩ := normalRank_attained fresh measure hinv P a
  change (∀ s, GroundTerm s → (indexedZeta P w s = 0 ↔ indexedZeta Q v s = 0)) ∧
    presentationRank measure Q = normalRank measure P a
  refine ⟨?_,hr⟩
  intro s _
  have he : indexedZeta Q v s = indexedZeta P a s := indexedZeta_normalSupport P a s
  rw [he,show indexedZeta P a s = supportInflate (indexedZeta P w s) from
    indexedZeta_inflate P w s,supportInflate_zero_iff]

end IntrinsicRank


/-! ## CR3.M: observational rank in every focus regime -/

inductive ScalarFocus
  | finite
  | goi
  | unit

def ScalarFocus.observes : ScalarFocus → ℝ≥0∞ → Prop
  | .finite, x => x < ∞
  | .goi, x => 0 < x ∧ x < ∞
  | .unit, x => x = 1

section FocusRank
universe u u'
variable {I : Type u} {H : Type u'} [Fintype I] [Fintype H]

/-- Finite relabeling of source indices preserves the ground sum. -/
theorem indexedZeta_equiv (e : I ≃ H) (P : H → Term Symbol) (w : H → ℝ≥0∞)
    (s : Term Symbol) :
    indexedZeta (P ∘ e) (w ∘ e) s = indexedZeta P w s := by
  classical
  unfold indexedZeta
  apply Finset.sum_bij (fun i _ => e i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply j⟩
    change Instance s (P (e (e.symm j)))
    rw [e.apply_symm_apply]
    exact (Finset.mem_filter.mp hj).2
  · intro i _
    rfl

theorem presentationRank_equiv (e : I ≃ H) (measure : Term Symbol → Nat)
    (P : H → Term Symbol) :
    presentationRank measure (P ∘ e) = presentationRank measure P := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    exact Finset.le_sup (f := fun j => measure (P j)) (Finset.mem_univ (e i))
  · apply Finset.sup_le
    intro j _
    have h := Finset.le_sup (f := fun i => measure ((P ∘ e) i)) (Finset.mem_univ (e.symm j))
    simpa only [presentationRank,Function.comp_apply,e.apply_symm_apply] using h

/-- Realize the attaining support in the source index universe.
A finite enumeration avoids equating that universe with the symbol
universe. Every selected pair is literally an original source pair. -/
theorem normalPair_attains
    (fresh : FreshSupply Symbol) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) :
    ∃ (n : Nat) (Q : ULift.{u} (Fin n) → GroundProbe.Pair Symbol)
      (v : ULift.{u} (Fin n) → ℝ≥0∞),
      (∀ s, indexedZeta (fun j => pack (Q j)) v s = indexedZeta (fun i => pack (P i)) w s) ∧
      presentationRank measure (fun j => pack (Q j)) = normalRank measure (fun i => pack (P i)) w ∧
      (∀ j, ∃ i, Q j = P i) := by
  classical
  let F := fun i => pack (P i)
  let S := normalSupport F w
  let e : ULift.{u} (Fin (Fintype.card ↥S)) ≃ ↥S :=
    Equiv.ulift.trans (Fintype.equivFin ↥S).symm
  let Q₀ : ↥S → GroundProbe.Pair Symbol := fun s => P (normalSource F w s)
  let v₀ : ↥S → ℝ≥0∞ := fun s => indexedNormal F w s.val
  obtain ⟨_,hr⟩ := normalRank_attained fresh measure hinv F w
  refine ⟨_,Q₀ ∘ e,v₀ ∘ e,?_,?_,?_⟩
  · intro s
    exact (indexedZeta_equiv e (fun j => pack (Q₀ j)) v₀ s).trans
      (indexedZeta_normalSupport F w s)
  · exact (presentationRank_equiv e measure (fun j => pack (Q₀ j))).trans hr
  · intro j
    exact ⟨normalSource F w (e j),rfl⟩

variable [DecidableEq Symbol]
variable {J : Type u} [Fintype J]

def FocusEquivalent (focus : ScalarFocus) (a b : Symbol)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞) : Prop :=
  ∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
    focus.observes (contextualScalar a b P w C c A + p) ↔
    focus.observes (contextualScalar a b Q v C c A + q)

noncomputable def focusRank (focus : ScalarFocus) (measure : Term Symbol → Nat)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) (p : ℝ≥0∞) : Nat :=
  match focus with
  | .finite | .goi =>
      if p < ∞ then normalRank measure (fun i => pack (P i)) w else 0
  | .unit =>
      if p < 1 then normalRank measure (fun i => pack (P i)) w
      else if p = 1 then supportRank measure (fun i => pack (P i)) w else 0

/-- No observationally equivalent finite flat programme can
use a smaller maximum resource measure. The zero rank in collapsed
regimes is included. -/
theorem focusRank_minimal
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (focus : ScalarFocus) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞)
    (h : FocusEquivalent focus a b P Q w v p q) :
    focusRank focus measure P w p ≤ presentationRank measure (fun j => pack (Q j)) := by
  cases focus with
  | finite =>
    rcases (finite_focus_all_iff fresh hne P Q w v p q).mp h with ⟨rfl,_⟩ | ⟨hp,_,hn⟩
    · simp [focusRank]
    · simpa only [focusRank,ite_eq_left hp] using
        normalRank_minimal measure hinv _ _ w v hn
  | goi =>
    rcases (goi_focus_iff fresh hne P Q w v p q).mp h with ⟨rfl,_⟩ | ⟨hp,_,_,hn⟩
    · simp [focusRank]
    · simpa only [focusRank,ite_eq_left hp] using
        normalRank_minimal measure hinv _ _ w v hn
  | unit =>
    rcases (unit_focus_all_iff fresh hne P Q w v p q).mp h with
      ⟨hp,_⟩ | ⟨_,hp,hn⟩ | ⟨rfl,_,hn⟩
    · simp [focusRank,not_lt_of_gt hp,ne_of_gt hp]
    · simpa only [focusRank,ite_eq_left hp] using
        normalRank_minimal measure hinv _ _ w v hn
    · simpa [focusRank] using supportRank_minimal fresh measure hinv _ _ w v hn

/-- One attaining finite flat programme for every regime. In the
collapsed regimes there are no forward clauses. The source scalar
is kept unchanged, even where the focus does not observe its value. -/
theorem focusRank_attained
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (focus : ScalarFocus) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) (p : ℝ≥0∞) :
    ∃ (n : Nat) (Q : ULift.{u} (Fin n) → GroundProbe.Pair Symbol)
      (v : ULift.{u} (Fin n) → ℝ≥0∞),
      FocusEquivalent focus a b P Q w v p p ∧
      presentationRank measure (fun j => pack (Q j)) = focusRank focus measure P w p ∧
      (∀ j, ∃ i, Q j = P i) := by
  classical
  have normal : ∃ (n : Nat) (Q : ULift.{u} (Fin n) → GroundProbe.Pair Symbol)
      (v : ULift.{u} (Fin n) → ℝ≥0∞),
      (∀ s, indexedNormal (fun i => pack (P i)) w s =
        indexedNormal (fun j => pack (Q j)) v s) ∧
      presentationRank measure (fun j => pack (Q j)) = normalRank measure (fun i => pack (P i)) w ∧
      (∀ j, ∃ i, Q j = P i) := by
    obtain ⟨n,Q,v,hz,hr,hs⟩ := normalPair_attains fresh measure hinv P w
    exact ⟨n,Q,v,(indexed_normal_iff fresh _ _ w v).mp (fun s _ => (hz s).symm),hr,hs⟩
  let E : ULift.{u} (Fin 0) → GroundProbe.Pair Symbol := fun j => Fin.elim0 j.down
  let z : ULift.{u} (Fin 0) → ℝ≥0∞ := fun j => Fin.elim0 j.down
  have hrE : presentationRank measure (fun j => pack (E j)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro j _
    exact Fin.elim0 j.down
  have hsE : ∀ j, ∃ i, E j = P i := fun j => Fin.elim0 j.down
  cases focus with
  | finite =>
    by_cases hp : p < ∞
    · obtain ⟨n,Q,v,hn,hr,hs⟩ := normal
      exact ⟨n,Q,v,(finite_focus_all_iff fresh hne P Q w v p p).mpr
        (Or.inr ⟨hp,hp,hn⟩),by simpa [focusRank,hp] using hr,hs⟩
    · have ht : p = ∞ := top_unique (le_of_not_gt hp)
      exact ⟨0,E,z,(finite_focus_all_iff fresh hne P E w z p p).mpr
        (Or.inl ⟨ht,ht⟩),by simpa [focusRank,hp] using hrE,hsE⟩
  | goi =>
    by_cases hp : p < ∞
    · obtain ⟨n,Q,v,hn,hr,hs⟩ := normal
      exact ⟨n,Q,v,(goi_focus_iff fresh hne P Q w v p p).mpr
        (Or.inr ⟨hp,hp,Iff.rfl,hn⟩),by simpa [focusRank,hp] using hr,hs⟩
    · have ht : p = ∞ := top_unique (le_of_not_gt hp)
      exact ⟨0,E,z,(goi_focus_iff fresh hne P E w z p p).mpr
        (Or.inl ⟨ht,ht⟩),by simpa [focusRank,hp] using hrE,hsE⟩
  | unit =>
    rcases lt_trichotomy p 1 with hp | rfl | hp
    · obtain ⟨n,Q,v,hn,hr,hs⟩ := normal
      exact ⟨n,Q,v,(unit_focus_below_one_iff fresh hne P Q w v p hp).mpr hn,
        by simpa [focusRank,hp] using hr,hs⟩
    · obtain ⟨n,Q,v,hz,hr,hs⟩ := normalPair_attains fresh measure hinv P (supportInflate ∘ w)
      have hn : ∀ s, GroundTerm s →
          (indexedZeta (fun i => pack (P i)) w s = 0 ↔
           indexedZeta (fun j => pack (Q j)) v s = 0) := by
        intro s _
        rw [hz,indexedZeta_inflate,supportInflate_zero_iff]
      exact ⟨n,Q,v,(unit_focus_at_one_iff fresh hne P Q w v).mpr hn,
        by simpa [focusRank,supportRank] using hr,hs⟩
    · exact ⟨0,E,z,(unit_focus_all_iff fresh hne P E w z p p).mpr
        (Or.inl ⟨hp,hp⟩),by simpa [focusRank,not_lt_of_gt hp,ne_of_gt hp] using hrE,hsE⟩

end FocusRank


/-! ## CR3.N: identify the saturated support with CR2 maxima -/

section PositiveBasis
universe u
variable {I : Type u} [Fintype I]

/-- Original positive patterns, with duplicates removed. -/
noncomputable def positivePatterns (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    Finset (Term Symbol) := by
  classical
  exact (Finset.univ.filter (fun i => w i ≠ 0)).image P

theorem mem_positivePatterns (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) : s ∈ positivePatterns P w ↔ ∃ i, w i ≠ 0 ∧ P i = s := by
  classical
  unfold positivePatterns
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]

/-- One representative per variant class with a positive source
coefficient. Zero coefficients contribute no qualitative support. -/
noncomputable def positiveRepresentatives (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    Finset (Term Symbol) := by
  classical
  exact (Finset.univ.filter (fun i => w i ≠ 0)).image (fun i => representative (P i))

theorem mem_positiveRepresentatives (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) :
    s ∈ positiveRepresentatives P w ↔ ∃ i, w i ≠ 0 ∧ representative (P i) = s := by
  classical
  unfold positiveRepresentatives
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]

theorem positiveRepresentatives_subset (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    positiveRepresentatives P w ⊆ representativeSupport P := by
  intro s hs
  obtain ⟨i,_,rfl⟩ := (mem_positiveRepresentatives P w s).mp hs
  exact mem_representativeSupport P i

theorem aggregate_inflate_top (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) :
    aggregate P (supportInflate ∘ w) s = ∞ ↔ s ∈ positiveRepresentatives P w := by
  classical
  rw [mem_positiveRepresentatives]
  unfold aggregate
  rw [ENNReal.sum_eq_top]
  constructor
  · rintro ⟨i,hi,ht⟩
    refine ⟨i,?_,(Finset.mem_filter.mp hi).2⟩
    intro hz
    have hzero : supportInflate (w i) = 0 := (supportInflate_zero_iff _).mpr hz
    exact ENNReal.zero_ne_top (hzero.symm.trans ht)
  · rintro ⟨i,hi,he⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,by
      simp [Function.comp_apply,supportInflate,hi]⟩

theorem aggregate_inflate_zero (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) (hs : s ∉ positiveRepresentatives P w) :
    aggregate P (supportInflate ∘ w) s = 0 := by
  classical
  unfold aggregate
  apply Finset.sum_eq_zero
  intro i hi
  apply (supportInflate_zero_iff _).mpr
  by_contra hn
  exact hs ((mem_positiveRepresentatives P w s).mpr ⟨i,hn,(Finset.mem_filter.mp hi).2⟩)

/-- Exact identification: the nonzero inflated normal support is
the CR2 maximal basis of the positive representative family. -/
theorem inflated_normalSupport_maximal (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) :
    s ∈ normalSupport P (supportInflate ∘ w) ↔
      Maximal (positiveRepresentatives P w).toList s := by
  classical
  let T := representativeSupport P
  let a := aggregate P (supportInflate ∘ w)
  let U := positiveRepresentatives P w
  have ha (t : Term Symbol) : a t = ∞ ↔ t ∈ U := aggregate_inflate_top P w t
  have hz (t : Term Symbol) (ht : t ∉ U) : a t = 0 := aggregate_inflate_zero P w t ht
  have hsub : U ⊆ T := positiveRepresentatives_subset P w
  have hm (t : Term Symbol) :
      StrictMasked T a t ↔ ∃ z ∈ U, Instance t z ∧ ¬ Instance z t := by
    constructor
    · rintro ⟨z,_,htz,hzt,hza⟩
      exact ⟨z,(ha z).mp hza,htz,hzt⟩
    · rintro ⟨z,hz,htz,hzt⟩
      exact ⟨z,hsub hz,htz,hzt,(ha z).mpr hz⟩
  rw [mem_normalSupport]
  constructor
  · rintro ⟨hs,hn⟩
    have hs' : representative s = s := representativeSupport_fixed P s hs
    change normalWeight T a (representative s) ≠ 0 at hn
    rw [hs'] at hn
    have hmask : ¬ StrictMasked T a s := by
      intro h
      exact hn (by simp [normalWeight,h])
    have hpos : s ∈ U := by
      by_contra h
      exact hn (by simp [normalWeight,hmask,hz s h])
    refine ⟨Finset.mem_toList.mpr hpos,?_⟩
    intro t ht hst
    by_contra hts
    exact hmask ((hm s).mpr ⟨t,Finset.mem_toList.mp ht,hst,hts⟩)
  · intro hs
    have hpos : s ∈ U := Finset.mem_toList.mp hs.1
    have ht : s ∈ T := hsub hpos
    refine ⟨ht,?_⟩
    change normalWeight T a (representative s) ≠ 0
    rw [representativeSupport_fixed P s ht]
    have hmask : ¬ StrictMasked T a s := by
      intro h
      obtain ⟨t,ht,hst,hts⟩ := (hm s).mp h
      exact hts (hs.2 t (Finset.mem_toList.mpr ht) hst)
    simp [normalWeight,hmask,(ha s).mpr hpos]

/-- Positive source patterns and their canonical representatives
cover each other by variants, with no fresh-alphabet hypothesis. -/
theorem positive_basis_equivalent (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    Equivalent (positivePatterns P w).toList (positiveRepresentatives P w).toList := by
  intro x
  constructor
  · rintro ⟨hg,s,hs,hxs⟩
    obtain ⟨i,hi,rfl⟩ := (mem_positivePatterns P w s).mp (Finset.mem_toList.mp hs)
    exact ⟨hg,representative (P i),Finset.mem_toList.mpr
      ((mem_positiveRepresentatives P w _).mpr ⟨i,hi,rfl⟩),
      hxs.trans (representative_variant (P i)).2⟩
  · rintro ⟨hg,s,hs,hxs⟩
    obtain ⟨i,hi,rfl⟩ := (mem_positiveRepresentatives P w s).mp (Finset.mem_toList.mp hs)
    exact ⟨hg,P i,Finset.mem_toList.mpr
      ((mem_positivePatterns P w _).mpr ⟨i,hi,rfl⟩),
      hxs.trans (representative_variant (P i)).1⟩

theorem supportRank_positive_representatives (measure : Term Symbol → Nat)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    supportRank measure P w = rank measure (maxima (positiveRepresentatives P w).toList) := by
  unfold supportRank normalRank
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    exact measure_le_rank measure _ s
      ((mem_maxima _ s).mpr ((inflated_normalSupport_maximal P w s).mp hs))
  · apply GroundBasis.rank_le
    intro s hs
    exact Finset.le_sup (f := measure)
      ((inflated_normalSupport_maximal P w s).mpr ((mem_maxima _ s).mp hs))

/-- The saturated rank is precisely CR2's maximal positive-basis
rank on the original patterns, for every variant-invariant measure. -/
theorem supportRank_positive_basis (fresh : FreshSupply Symbol)
    (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    supportRank measure P w = rank measure (maxima (positivePatterns P w).toList) := by
  rw [supportRank_positive_representatives]
  exact (rank_invariant fresh measure hinv _ _ (positive_basis_equivalent P w)).symm


/-- Finite positive coefficients cannot mask any source variant.
The canonical quantitative rank is then exactly the listed rank. -/
theorem normalRank_of_finite_positive (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (hpos : ∀ i, w i ≠ 0) (hfin : ∀ i, w i < ∞) :
    normalRank measure P w = presentationRank measure P := by
  classical
  have hagg (s : Term Symbol) : aggregate P w s ≠ ∞ := by
    unfold aggregate
    exact ENNReal.sum_ne_top.mpr (fun i _ => (hfin i).ne)
  apply le_antisymm
  · exact normalRank_minimal measure hinv P P w w (fun _ => rfl)
  · apply Finset.sup_le
    intro i _
    let s := representative (P i)
    have hs : s ∈ representativeSupport P := mem_representativeSupport P i
    have ha : aggregate P w s ≠ 0 := by
      intro hz
      have hl : w i ≤ aggregate P w s := by
        unfold aggregate
        exact Finset.single_le_sum (fun j _ => zero_le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
      rw [hz] at hl
      exact hpos i (le_antisymm hl zero_le)
    have hm : ¬ StrictMasked (representativeSupport P) (aggregate P w) s := by
      rintro ⟨t,_,_,_,ht⟩
      exact hagg t ht
    have hn : s ∈ normalSupport P w := by
      apply (mem_normalSupport P w s).mpr
      refine ⟨hs,?_⟩
      unfold indexedNormal
      rw [representativeSupport_fixed P s hs]
      simpa [normalWeight,hm] using ha
    have h := Finset.le_sup (f := measure) hn
    rw [hinv s (P i) (representative_variant (P i))] at h
    exact h

/-- If one positive pattern subsumes every positive source pattern,
the saturated rank is the measure of that broad pattern alone.
This is independent of the coefficient magnitudes. -/
theorem supportRank_of_dominant (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) (i : I)
    (hi : w i ≠ 0)
    (hdom : ∀ j, w j ≠ 0 → Instance (P j) (P i)) :
    supportRank measure P w = measure (P i) := by
  classical
  let s := representative (P i)
  let U := positiveRepresentatives P w
  have hs : s ∈ U := (mem_positiveRepresentatives P w s).mpr ⟨i,hi,rfl⟩
  have hc (t : Term Symbol) (ht : t ∈ U) : Instance t s := by
    obtain ⟨j,hj,rfl⟩ := (mem_positiveRepresentatives P w t).mp ht
    exact (representative_variant (P j)).1.trans
      ((hdom j hj).trans (representative_variant (P i)).2)
  have hmax : Maximal U.toList s :=
    ⟨Finset.mem_toList.mpr hs,fun t ht _ => hc t (Finset.mem_toList.mp ht)⟩
  unfold supportRank normalRank
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    have hm := (inflated_normalSupport_maximal P w t).mp ht
    have hts := hc t (Finset.mem_toList.mp hm.1)
    have hst := hm.2 s (Finset.mem_toList.mpr hs) hts
    exact le_of_eq (hinv t (P i) ⟨hts.trans (representative_variant (P i)).1,
      (representative_variant (P i)).2.trans hst⟩)
  · have h := Finset.le_sup (f := measure)
      ((inflated_normalSupport_maximal P w s).mpr hmax)
    rw [hinv s (P i) (representative_variant (P i))] at h
    exact h

end PositiveBasis


/-! ## CR3.P: concrete scanner-template residual rank gap

This is a statement about the two public patterns as a finite
weighted presentation, not yet a statement about their coefficients
after actual weighted hiding of the scanner source.
-/
section ScannerResidual
open ResourceScanner ResourceOverlay ResourceClosure

def scannerBroadPair (D : Nat) : GroundProbe.Pair Sym :=
  (record D 0 .enter (.var 0) (.symbol .stop),
   record D 0 .done (.var 0) (.symbol .stop))

def scannerFinePair (D : Nat) : GroundProbe.Pair Sym :=
  (template D .enter,template D .done)

def scannerResidualPairs (D : Nat) : Bool → GroundProbe.Pair Sym
  | false => scannerBroadPair D
  | true => scannerFinePair D

private theorem scanner_pad_subst (n : Nat) (t : T) (ρ : Nat → T) :
    (padN n t).subst ρ = padN n (t.subst ρ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [padN,Term.subst_pair,Term.subst_symbol,ih]

private theorem scanner_ballast_subst (D i : Nat) (ρ : Nat → T) :
    (ballast D i).subst ρ = ballast D i := by
  unfold ballast
  rw [scanner_pad_subst,Term.subst_symbol]

private theorem scanner_record_subst (D i : Nat) (q : Phase) (F C : T) (ρ : Nat → T) :
    (record D i q F C).subst ρ = record D i q (F.subst ρ) (C.subst ρ) := by
  simp only [record,Term.subst_pair,Term.subst_symbol,scanner_ballast_subst,scanner_pad_subst]

theorem scanner_fine_instance_broad (D : Nat) :
    Instance (pack (scannerFinePair D)) (pack (scannerBroadPair D)) := by
  apply (pack_instance _ _).mpr
  refine ⟨fun _ => fullTree D 0,?_,?_⟩ <;>
    simp only [scannerFinePair,scannerBroadPair,template,scanner_record_subst,
      Term.subst_var,Term.subst_symbol]

theorem scanner_broad_measure (D : Nat) :
    leftHoles (pack (scannerBroadPair D)) = 1 := by
  change holes (record D 0 .enter (.var 0) (.symbol .stop)) = 1
  rw [← measure_ones 0]
  simp only [measure_record,ResourceClosure.measure,Nat.add_zero]

theorem scanner_fine_measure (D : Nat) :
    leftHoles (pack (scannerFinePair D)) = 2^D :=
  template_holes D .enter

theorem scanner_residual_presentationRank (D : Nat) :
    presentationRank leftHoles (fun i => pack (scannerResidualPairs D i)) = 2^D := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    cases i with
    | false =>
      change leftHoles (pack (scannerBroadPair D)) ≤ 2^D
      rw [scanner_broad_measure]
      have h : 0 < (2 : Nat)^D := Nat.pow_pos (by decide)
      omega
    | true =>
      change leftHoles (pack (scannerFinePair D)) ≤ 2^D
      rw [scanner_fine_measure]
  · have h := Finset.le_sup
      (f := fun i => leftHoles (pack (scannerResidualPairs D i))) (Finset.mem_univ true)
    change leftHoles (pack (scannerFinePair D)) ≤ _ at h
    rw [scanner_fine_measure] at h
    exact h

/-- The two public scanner patterns have exponential quantitative
rank but qualitative rank one, for every finite positive choice of
their coefficients. No equality of the two coefficients is needed. -/
theorem scanner_residual_rank_gap (D : Nat) (w : Bool → ℝ≥0∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    normalRank leftHoles (fun i => pack (scannerResidualPairs D i)) w = 2^D ∧
    supportRank leftHoles (fun i => pack (scannerResidualPairs D i)) w = 1 := by
  constructor
  · rw [normalRank_of_finite_positive leftHoles leftHoles_variant _ w hp hf,
      scanner_residual_presentationRank]
  · rw [supportRank_of_dominant leftHoles leftHoles_variant _ w false (hp false) (by
      intro j _
      cases j with
      | false => exact Instance.refl _
      | true => exact scanner_fine_instance_broad D)]
    exact scanner_broad_measure D

/-- All three nonsaturated observational ranks exhibit the gap
against unit saturation on this same public pattern family. -/
theorem scanner_residual_focus_ranks (D : Nat) (w : Bool → ℝ≥0∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    focusRank .finite leftHoles (scannerResidualPairs D) w 0 = 2^D ∧
    focusRank .goi leftHoles (scannerResidualPairs D) w 0 = 2^D ∧
    focusRank .unit leftHoles (scannerResidualPairs D) w 0 = 2^D ∧
    focusRank .unit leftHoles (scannerResidualPairs D) w 1 = 1 := by
  obtain ⟨hn,hg⟩ := scanner_residual_rank_gap D w hp hf
  simp [focusRank,hn,hg]

end ScannerResidual


/-! ## CR3.Q: automorphism weight of actual scanner paths -/

section ScannerAutomorphisms
open ResourceInteraction ResourceScanner
universe u
variable {H : Type u}

/-- An exhaustive open directed order has no nontrivial instance
automorphism. Fix the unique predecessor-free vertex, then follow
the unique outgoing edge. This proof uses the actual linked relation. -/
theorem ordered_open_autCard_one {F : H → Flow Symbol} {A : Symbol → Prop}
    {δ : Interaction H} {d : Nat} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Admissible (programme F) A)
    (hc : ¬ Edge δ (x d) (x 0)) :
    InstanceIso.autCard δ = 1 := by
  apply InstanceIso.autCard_eq_one_iff.mpr
  intro f n
  let X : (i : Nat) → i ≤ d → Fin δ.instances.length :=
    fun i hi => ⟨x i,ho.1.1 i hi⟩
  have hno (v : Nat) : ¬ Edge δ v (x 0) := by
    intro he
    have hv := start_incoming ho ha he
    exact hc (hv ▸ he)
  have hstart : f.toEquiv (X 0 (Nat.zero_le _)) = X 0 (Nat.zero_le _) := by
    obtain ⟨k,hk,he⟩ := ho.2.1 _ (f.toEquiv (X 0 (Nat.zero_le _))).isLt
    have hk0 : k = 0 := by
      by_contra hne
      have hpred : k-1 < d := by omega
      have hE := ho.1.2.2 (k-1) hpred
      rw [show k-1+1 = k by omega,he] at hE
      let p := f.toEquiv.symm (X (k-1) (by omega))
      have H : Edge δ p.val (x 0) := by
        apply (f.linked_iff p (X 0 (Nat.zero_le _)) 1 0).mpr
        have hp : f.toEquiv p = X (k-1) (by omega) := f.toEquiv.apply_symm_apply _
        rw [hp]
        exact hE
      exact hno _ H
    subst k
    exact Fin.ext he.symm
  have hfix : ∀ i (hi : i ≤ d), f.toEquiv (X i hi) = X i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact hstart
    | succ i ih =>
      intro hi
      have hi' : i ≤ d := by omega
      have he : Edge δ (x i) (x (i+1)) := ho.1.2.2 i (by omega)
      have hE := (f.linked_iff (X i hi') (X (i+1) hi) 1 0).mp he
      rw [ih hi'] at hE
      exact Fin.ext (edge_out ha.disjoint hE he)
  obtain ⟨i,hi,he⟩ := ho.2.1 n.val n.isLt
  have hn : X i hi = n := Fin.ext he
  rw [← hn]
  exact hfix i hi

/-- In particular all accepted interactions of the split scanner
have unit automorphism cardinality, without any positivity or
weight restriction. -/
theorem split_scanner_autCard_one (D : Nat) (δ : Interaction (ResourceScanner.Split.SplitSource D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed) :
    InstanceIso.autCard δ = 1 := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  exact ordered_open_autCard_one ho ha.admissible (ResourceScanner.Split.no_closed_cycle ho ha)

theorem split_scanner_groupoidWeight (D : Nat) (δ : Interaction (ResourceScanner.Split.SplitSource D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed)
    (w : ResourceScanner.Split.SplitSource D → ℝ≥0∞) :
    groupoidWeight w δ = interactionWeight w δ := by
  simp [groupoidWeight,split_scanner_autCard_one D δ ha]


/-- An exhaustive order enumerates all instances bijectively. -/
noncomputable def orderEquiv {δ : Interaction H} {d : Nat} {x : Nat → Nat}
    (ho : Order δ d x) : Fin (d+1) ≃ Fin δ.instances.length :=
  Equiv.ofBijective (fun i => ⟨x i,ho.1.1 i (by omega)⟩) (by
    constructor
    · intro i j h
      exact Fin.ext (ho.1.2.1 i (by omega) j (by omega) (congrArg Fin.val h))
    · intro n
      obtain ⟨i,hi,he⟩ := ho.2.1 n.val n.isLt
      exact ⟨⟨i,by omega⟩,Fin.ext he⟩)

theorem orderEquiv_val {δ : Interaction H} {d : Nat} {x : Nat → Nat}
    (ho : Order δ d x) (i : Fin (d+1)) :
    (orderEquiv ho i).val = x i := rfl

theorem ordered_open_edge_iff {δ : Interaction H} {d : Nat} {x : Nat → Nat}
    (ho : Order δ d x) (hc : ¬ Edge δ (x d) (x 0))
    (i j : Fin (d+1)) :
    Edge δ (x i) (x j) ↔ i.val < d ∧ j.val = i.val+1 := by
  constructor
  · intro h
    rcases ho.2.2 i (by omega) j (by omega) h with he | ⟨hi,hj⟩
    · exact he
    · exact False.elim (hc (by simpa only [hi,hj] using h))
  · rintro ⟨hi,hj⟩
    rw [hj]
    exact ho.1.2.2 i hi

/-- Every link of a two-literal programme is a directed edge or its
reverse, with the corresponding literal positions. -/
theorem ordered_link_shape_iff {F : H → Flow Symbol} {A : Symbol → Prop}
    {δ : Interaction H} (ha : δ.Admissible (programme F) A)
    (n m p q : Nat) :
    δ.Linked ⟨n,p⟩ ⟨m,q⟩ ↔
      (p = 1 ∧ q = 0 ∧ Edge δ n m) ∨ (p = 0 ∧ q = 1 ∧ Edge δ m n) := by
  constructor
  · intro h
    have hs : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by
      rcases h with h | h
      · rcases link_shape ha h with h' | h'
        · exact Or.inl ⟨congrArg Occurrence.pos h'.1,congrArg Occurrence.pos h'.2⟩
        · exact Or.inr ⟨congrArg Occurrence.pos h'.1,congrArg Occurrence.pos h'.2⟩
      · rcases link_shape ha h with h' | h'
        · exact Or.inr ⟨congrArg Occurrence.pos h'.2,congrArg Occurrence.pos h'.1⟩
        · exact Or.inl ⟨congrArg Occurrence.pos h'.2,congrArg Occurrence.pos h'.1⟩
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl,h⟩
    · exact Or.inr ⟨rfl,rfl,Interaction.Linked.symm h⟩
  · rintro (⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩)
    · exact h
    · exact Interaction.Linked.symm h

/-- Equal ordered source labels determine an actual instance
isomorphism of exhaustive open two-literal interactions. -/
noncomputable def ordered_open_iso {F : H → Flow Symbol} {A : Symbol → Prop}
    {δ γ : Interaction H} {d : Nat} {x y : Nat → Nat}
    (ho : Order δ d x) (hg : Order γ d y)
    (ha : δ.Admissible (programme F) A) (hb : γ.Admissible (programme F) A)
    (hc : ¬ Edge δ (x d) (x 0)) (hd : ¬ Edge γ (y d) (y 0))
    (hl : ∀ i : Fin (d+1), γ.instances[orderEquiv hg i] = δ.instances[orderEquiv ho i]) :
    InstanceIso δ γ where
  toEquiv := (orderEquiv ho).symm.trans (orderEquiv hg)
  index_eq n := by
    let i := (orderEquiv ho).symm n
    have he := hl i
    have hi : orderEquiv ho i = n := (orderEquiv ho).apply_symm_apply n
    exact he.trans (congrArg (fun k : Fin δ.instances.length => δ.instances[k]) hi)
  linked_iff n m p q := by
    let i := (orderEquiv ho).symm n
    let j := (orderEquiv ho).symm m
    have hi : orderEquiv ho i = n := (orderEquiv ho).apply_symm_apply n
    have hj : orderEquiv ho j = m := (orderEquiv ho).apply_symm_apply m
    change δ.Linked ⟨n,p⟩ ⟨m,q⟩ ↔
      γ.Linked ⟨orderEquiv hg i,p⟩ ⟨orderEquiv hg j,q⟩
    rw [← hi,← hj,ordered_link_shape_iff ha,ordered_link_shape_iff hb]
    simp only [orderEquiv_val,ordered_open_edge_iff ho hc,ordered_open_edge_iff hg hd]

/-- The length and indexed lookup of a read word determine its
depth and all labels. -/
theorem wordFrom_length_exact (f : Nat → Flow ResourceScanner.Sym) (s d : Nat) :
    (wordFrom f s d).length = d+1 := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [wordFrom,List.length_cons,ih]

theorem wordFrom_lookup_exact (f : Nat → Flow ResourceScanner.Sym) (s d i : Nat)
    (hi : i ≤ d) : (wordFrom f s d)[i]? = some (f (s+i)) := by
  induction d generalizing s i with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simp [wordFrom]
  | succ d ih =>
    cases i with
    | zero => simp [wordFrom]
    | succ i =>
      simp only [wordFrom,List.getElem?_cons_succ]
      rw [ih (s+1) i (by omega),show s+1+i = s+(i+1) by omega]

/-- Two accepted split scanner interactions have isomorphic
instance carriers: exact word uniqueness fixes both length and
every source label, while open order fixes every link. -/
theorem split_scanner_unique_iso (D : Nat)
    (δ γ : Interaction (ResourceScanner.Split.SplitSource D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed)
    (hb : γ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed) :
    Nonempty (InstanceIso δ γ) := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  obtain ⟨e,y,hg⟩ := order_exists hb.admissible
  have hc := ResourceScanner.Split.no_closed_cycle ho ha
  have hd := ResourceScanner.Split.no_closed_cycle hg hb
  obtain ⟨ρ,hρ⟩ := ha.solvable
  obtain ⟨τ,hτ⟩ := hb.solvable
  have hw := ResourceScanner.Split.split_open_word_exact ho ha hc ρ hρ
  have hv := ResourceScanner.Split.split_open_word_exact hg hb hd τ hτ
  have he := hw.trans hv.symm
  have hlen := congrArg List.length he
  rw [wordFrom_length_exact,wordFrom_length_exact] at hlen
  have hde : d = e := by omega
  subst e
  refine ⟨ordered_open_iso ho hg ha.admissible hb.admissible hc hd ?_⟩
  intro i
  have hi : i.val ≤ d := by omega
  have hlookup := congrArg (fun L : List (Flow ResourceScanner.Sym) => L[i.val]?) he
  rw [wordFrom_lookup_exact _ _ _ _ hi,wordFrom_lookup_exact _ _ _ _ hi] at hlookup
  simp only [Nat.zero_add] at hlookup
  have hf := Option.some.inj hlookup
  rw [ResourceScanner.Split.flowAt_eq _ (ho.1.1 _ hi),
    ResourceScanner.Split.flowAt_eq _ (hg.1.1 _ hi)] at hf
  exact Subtype.ext hf.symm


/-- The exact word determines a single closed execution class. -/
theorem split_scanner_closed_subsingleton (D : Nat) :
    Subsingleton (Execution (ResourceInteraction.programme
      (Subtype.val : ResourceScanner.Split.SplitSource D → Flow ResourceScanner.Sym))
      ResourceScanner.Split.selected .closed) := by
  constructor
  intro c c'
  let P := ResourceInteraction.programme
    (Subtype.val : ResourceScanner.Split.SplitSource D → Flow ResourceScanner.Sym)
  let A := ResourceScanner.Split.selected
  let δ := Execution.rep P A .closed c
  let γ := Execution.rep P A .closed c'
  have ha := Execution.rep_accepted P A .closed c
  have hb := Execution.rep_accepted P A .closed c'
  have h := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible ha.admissible)
    (linksAtInstances_of_admissible hb.admissible)).mpr
      (split_scanner_unique_iso D δ γ ha hb)
  exact (Execution.mk_out P A .closed c).symm.trans
    ((Quotient.sound h).trans (Execution.mk_out P A .closed c'))

/-- Every selected literal must have a partner before closed and
structurally maximal completion may be identified. This is a
source-side obligation, independent of solvability of whole paths. -/
theorem maximal_closed_of_partners {F : H → Clause Symbol} {A : Symbol → Prop}
    (hp : ∀ i (k : Nat) a, (F i)[k]? = some (Item.literal a) →
      A a.symbol → HasPartner F a)
    (δ : Interaction H) :
    δ.Accepted F A .maximal ↔ δ.Accepted F A .closed := by
  constructor
  · intro h
    refine ⟨h.admissible,h.solvable,?_⟩
    intro o a ho hs
    obtain ⟨i,_,hi⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp ho)
    exact h.complete o a ho ⟨hs,hp i o.pos a hi hs⟩
  · intro h
    exact ⟨h.admissible,h.solvable,fun o a ho hs => h.complete o a ho hs.1⟩

/-- Conditional weighted-hiding quotient uniqueness. The explicit
partner hypothesis is not discharged by a closed execution theorem. -/
theorem split_scanner_enriched_subsingleton (D : Nat)
    (hp : ∀ (i : ResourceScanner.Split.SplitSource D) (k : Nat) a,
      (ResourceInteraction.programme Subtype.val i)[k]? = some (Item.literal a) →
      ResourceScanner.Split.selected a.symbol →
        HasPartner (ResourceInteraction.programme Subtype.val :
          ResourceScanner.Split.SplitSource D → Clause ResourceScanner.Sym) a) :
    Subsingleton (EnrichedExecution
      (EnrichedObject.embed (ResourceInteraction.programme
        (Subtype.val : ResourceScanner.Split.SplitSource D → Flow ResourceScanner.Sym)))
      ResourceScanner.Split.selected) := by
  constructor
  intro c c'
  let P := ResourceInteraction.programme
    (Subtype.val : ResourceScanner.Split.SplitSource D → Flow ResourceScanner.Sym)
  let X := EnrichedObject.embed P
  let A := ResourceScanner.Split.selected
  let δ := EnrichedExecution.rep X A c
  let γ := EnrichedExecution.rep X A c'
  have ha := EnrichedExecution.rep_accepted X A c
  have hb := EnrichedExecution.rep_accepted X A c'
  have hδ : δ.Accepted P A .closed :=
    (maximal_closed_of_partners hp δ).mp (EnrichedObject.accepted_embed.mp ha)
  have hγ : γ.Accepted P A .closed :=
    (maximal_closed_of_partners hp γ).mp (EnrichedObject.accepted_embed.mp hb)
  have hi := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible hδ.admissible)
    (linksAtInstances_of_admissible hγ.admissible)).mpr
      (split_scanner_unique_iso D δ γ hδ hγ)
  exact (EnrichedExecution.mk_rep X A c).symm.trans
    ((EnrichedExecution.mk_eq_mk X A).mpr hi |>.trans (EnrichedExecution.mk_rep X A c'))


/-! ## CR3.T: discharge the maximal-completion partner condition -/

open ResourceScanner.Split in
private theorem split_partner_var (s : ResourceScanner.Sym) (t : ResourceScanner.T)
    (sg sg' : Sign) (hne : sg ≠ sg') :
    Literal.Complementary ⟨sg,s,t⟩ ⟨sg',s,.var 0⟩ := by
  refine ⟨hne,rfl,Term.var,fun _ => t,?_⟩
  exact Term.subst_id t

open ResourceScanner.Split in
private theorem split_partner_of_output (D : Nat)
    (f : Flow ResourceScanner.Sym) (hf : f ∈ combined D)
    (a : Literal ResourceScanner.Sym)
    (hc : a.Complementary ⟨.pos,f.output,f.right⟩) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)) a :=
  ⟨⟨f,hf⟩,1,_,rfl,hc⟩

open ResourceScanner.Split in
private theorem split_partner_of_input (D : Nat)
    (f : Flow ResourceScanner.Sym) (hf : f ∈ combined D)
    (a : Literal ResourceScanner.Sym)
    (hc : a.Complementary ⟨.neg,f.input,f.left⟩) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)) a :=
  ⟨⟨f,hf⟩,0,_,rfl,hc⟩

open ResourceScanner.Split in
private theorem split_exit_partner (D : Nat) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))
      ⟨.neg,.p,(exit D).left⟩ := by
  cases D with
  | zero =>
    have hm : leaf 0 ∈ source 0 := by simp [source]
    apply split_partner_of_output 0 (splitFlow (leaf 0)) (split_mem 0 _ hm)
    refine ⟨by decide,rfl,Term.var,
      fun n => if n = 0 then .var 0 else .symbol .stop,?_⟩
    change (record 0 0 .done (.var 0) (.symbol .stop)).subst Term.var =
      (record 0 0 .done (.var 0) (.var 1)).subst _
    rw [Term.subst_id,scanner_record_subst]
    rfl
  | succ D =>
    have hm : upR (D+1) 0 ∈ source (D+1) := by
      unfold source
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),by simp⟩
    apply split_partner_of_output (D+1) (splitFlow (upR (D+1) 0))
      (split_mem (D+1) _ hm)
    refine ⟨by change Sign.neg ≠ Sign.pos; decide,rfl,
      fun _ => .pair (.var 0) (.var 1),
      fun n => if n = 2 then .symbol .stop else .var n,?_⟩
    change (record (D+1) 0 .done (.var 0) (.symbol .stop)).subst _ =
      (record (D+1) 0 .done (.pair (.var 0) (.var 1)) (.var 2)).subst _
    rw [scanner_record_subst,scanner_record_subst]
    rfl

open ResourceScanner.Split in
private theorem split_negative_partner (D : Nat) (f : Flow ResourceScanner.Sym)
    (hf : f ∈ combined D) (hs : ResourceScanner.Split.selected f.input) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))
      ⟨.neg,f.input,f.left⟩ := by
  rw [combined,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have hg' := (List.mem_filter.mp hg).1
    have ho : g.output = .p := of_decide_eq_true (List.mem_filter.mp hg).2
    rcases source_input_cases D g hg' with ha | hp
    · have he := source_input_a D g hg' ha
      subst g
      change ResourceScanner.Split.selected .a at hs
      simp [ResourceScanner.Split.selected,q] at hs
    · have hin := (split_hidden g hp ho).1
      apply split_partner_of_output D wire (wire_mem D)
      rw [hin]
      exact split_partner_var q _ .neg .pos (by decide)
  · simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have hm : entry D ∈ source D := by simp [source]
      apply split_partner_of_output D (splitFlow (entry D)) (split_mem D _ hm)
      exact (split_partner_var .p _ .pos .neg (by decide)).symm
    · exact split_exit_partner D

open ResourceScanner.Split in
private theorem split_positive_partner (D : Nat) (f : Flow ResourceScanner.Sym)
    (hf : f ∈ combined D) (hs : ResourceScanner.Split.selected f.output) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))
      ⟨.pos,f.output,f.right⟩ := by
  rw [combined,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have hg' := (List.mem_filter.mp hg).1
    have ho : g.output = .p := of_decide_eq_true (List.mem_filter.mp hg).2
    rcases source_input_cases D g hg' with ha | hp
    · have he := source_input_a D g hg' ha
      subst g
      apply split_partner_of_input D wire (wire_mem D)
      exact split_partner_var .p _ .pos .neg (by decide)
    · have hout := (split_hidden g hp ho).2
      apply split_partner_of_input D wire (wire_mem D)
      rw [hout]
      exact split_partner_var .p _ .pos .neg (by decide)
  · simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have hm : leaf D ∈ source D := by simp [source]
      apply split_partner_of_input D (splitFlow (leaf D)) (split_mem D _ hm)
      exact (split_partner_var q _ .neg .pos (by decide)).symm
    · simp [exit,ResourceScanner.Split.selected,q] at hs

open ResourceScanner.Split in
/-- Every ResourceScanner.Split.selected source literal of the split scanner has an
actual complementary source partner. The boundary exit uses the
leaf at depth zero and the final return rule at positive depth. -/
theorem split_scanner_partners (D : Nat) (i : SplitSource D) (k : Nat)
    (a : Literal ResourceScanner.Sym)
    (hi : (ResourceInteraction.programme Subtype.val i)[k]? = some (Item.literal a))
    (hs : ResourceScanner.Split.selected a.symbol) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)) a := by
  rcases k with _ | _ | k
  · have he : (⟨.neg,i.val.input,i.val.left⟩ : Literal ResourceScanner.Sym) = a :=
      Item.literal.inj (Option.some.inj hi)
    subst a
    exact split_negative_partner D i.val i.property hs
  · have he : (⟨.pos,i.val.output,i.val.right⟩ : Literal ResourceScanner.Sym) = a :=
      Item.literal.inj (Option.some.inj hi)
    subst a
    exact split_positive_partner D i.val i.property hs
  · simp [ResourceInteraction.programme,Flow.clause] at hi

open ResourceScanner.Split in
theorem split_scanner_maximal_iff_closed (D : Nat) (δ : Interaction (SplitSource D)) :
    δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .maximal ↔
      δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed :=
  maximal_closed_of_partners (split_scanner_partners D) δ

open ResourceScanner.Split in
theorem split_scanner_weighted_subsingleton (D : Nat) :
    Subsingleton (EnrichedExecution
      (EnrichedObject.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))) ResourceScanner.Split.selected) :=
  split_scanner_enriched_subsingleton D (split_scanner_partners D)


open ResourceScanner.Split in
/-- A public symbolic run supplies an actual accepted class.
Combined with uniqueness, this gives exactly one enriched class. -/
theorem split_scanner_weighted_unique (D : Nat) :
    ∃ c : EnrichedExecution
      (EnrichedObject.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))) ResourceScanner.Split.selected,
      ∀ c', c' = c := by
  obtain ⟨δ,d,x,ρ,ho,ha,hc,hs,hl,hr⟩ :=
    split_word_witness D _ _ (public_symbolic D)
  let P := ResourceInteraction.programme
    (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)
  let X := EnrichedObject.embed P
  have hm : X.Accepted ResourceScanner.Split.selected δ :=
    EnrichedObject.accepted_embed.mpr ((split_scanner_maximal_iff_closed D δ).mpr ha)
  exact ⟨EnrichedExecution.mk X ResourceScanner.Split.selected δ hm,
    fun c' => (split_scanner_weighted_subsingleton D).allEq c' _⟩

open ResourceScanner.Split in
/-- The unique hidden class carries exactly the product of its
representative's source weights, with no symmetry denominator. -/
theorem split_scanner_hiddenWeight_product (D : Nat)
    (w : SplitSource D → ℝ≥0∞)
    (c : EnrichedExecution
      (EnrichedObject.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))) ResourceScanner.Split.selected) :
    hiddenWeight _ w ResourceScanner.Split.selected c =
      interactionWeight w (EnrichedExecution.rep _ ResourceScanner.Split.selected c) := by
  let P := ResourceInteraction.programme
    (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)
  let X := EnrichedObject.embed P
  let δ := EnrichedExecution.rep X ResourceScanner.Split.selected c
  have ha : δ.Accepted P ResourceScanner.Split.selected .closed :=
    (split_scanner_maximal_iff_closed D δ).mp
      (EnrichedObject.accepted_embed.mp (EnrichedExecution.rep_accepted X ResourceScanner.Split.selected c))
  exact split_scanner_groupoidWeight D δ ha w


/-! ## CR3.V: principal ordinary residual of the unique hidden class -/

open ResourceScanner.Split in
/-- The public symbolic witness and principal factorization identify
the actual ordinary resolvent up to mutual substitution. Labels
of the enriched residual are not identified with its values. -/
theorem split_scanner_principal_values (D : Nat)
    (δ : Interaction (SplitSource D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val)
      ResourceScanner.Split.selected .closed) :
    Clause.Variant (δ.resolvent (ResourceInteraction.programme Subtype.val))
      (GroundProbe.flowClause .a .b (template D .enter) (template D .done)) := by
  let P := ResourceInteraction.programme
    (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  have hc := no_closed_cycle ho ha
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
  have hm := Interaction.unifier_principal hμ
  have hr := split_open_run ho ha hc μ hm.1
  obtain ⟨F,hF,hx,hy⟩ := (public_exact D _ _).mp hr
  obtain ⟨σ,hσ⟩ := fullTree_instance D 0 F hF
  have hp := split_resolventWith_pair ho ha hc μ
  have hforward : Clause.InstanceOf
      (GroundProbe.flowClause .a .b (template D .enter) (template D .done))
      (δ.resolvent P) := by
    refine ⟨σ,?_⟩
    change δ.unifier P = some μ at hμ
    rw [Interaction.resolvent,hμ,Option.getD_some]
    have hleft : (template D .enter).subst σ =
        (leftArg Subtype.val δ (x 0)).subst μ := by
      rw [template,scanner_record_subst,hσ,Term.subst_symbol]
      exact hx.symm
    have hright : (template D .done).subst σ =
        (rightArg Subtype.val δ (x d)).subst μ := by
      rw [template,scanner_record_subst,hσ,Term.subst_symbol]
      exact hy.symm
    simpa only [GroundProbe.flowClause,Clause.subst,List.map_cons,List.map_nil,
      Item.subst,Literal.subst,hleft,hright] using hp.symm
  obtain ⟨γ,e,y,ν,hg,hb,hd,hn,hleft,hright⟩ :=
    split_word_witness D _ _ (public_symbolic D)
  obtain ⟨τ,hτ⟩ := Interaction.solvable_iff_unifier.mp hb.solvable
  have ht := Interaction.unifier_principal hτ
  have hfactor := Interaction.resolventWith_instanceOf ht hn
  have hpair := split_resolventWith_pair hg hb hd ν
  rw [hleft,hright] at hpair
  have hγ : Clause.InstanceOf (γ.resolvent P)
      (GroundProbe.flowClause .a .b (template D .enter) (template D .done)) := by
    change γ.unifier P = some τ at hτ
    rw [Interaction.resolvent,hτ,Option.getD_some]
    exact hfactor.trans (Clause.InstanceOf.of_perm hpair)
  obtain ⟨iso⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible ha.admissible)
    (linksAtInstances_of_admissible hb.admissible)).mpr
      (split_scanner_unique_iso D δ γ ha hb)
  exact ⟨(iso.resolvent_variant P).1.trans hγ,hforward⟩

open ResourceScanner.Split in
/-- The values of the enriched residual are the specialized scanner
pattern, up to clause variants. This is a value projection only. -/
theorem split_scanner_enriched_principal_values (D : Nat)
    (c : EnrichedExecution
      (EnrichedObject.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)))
      ResourceScanner.Split.selected) :
    Clause.Variant (EnrichedExecution.residual
      (EnrichedObject.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)))
      ResourceScanner.Split.selected c).values
      (GroundProbe.flowClause .a .b (template D .enter) (template D .done)) := by
  let P := ResourceInteraction.programme
    (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)
  let X := EnrichedObject.embed P
  let A := ResourceScanner.Split.selected
  let δ := EnrichedExecution.rep X A c
  have ha : δ.Accepted P A .closed :=
    (split_scanner_maximal_iff_closed D δ).mp
      (EnrichedObject.accepted_embed.mp (EnrichedExecution.rep_accepted X A c))
  change Clause.Variant ((X.residual δ).values) _
  rw [EnrichedObject.residual_embed_values]
  exact split_scanner_principal_values D δ ha

end ScannerAutomorphisms


/-! ## CR3.W: scalar-only erasure of enriched labels and obligations

This deliberately does not assert equivalence of nonempty labelled
residuals. An empty residual forces every occurrence to be linked,
so completeness becomes independent of the labels and support.
-/
section ScalarErasure
universe u
variable {H : Type u} [DecidableEq Symbol]
variable (X Y : EnrichedObject H Symbol) (A : Symbol → Prop)

theorem enriched_scalar_iff (δ : Interaction H) :
    (X.Accepted A δ ∧ X.residual δ = []) ↔
      (δ.Admissible X.values A ∧ δ.Solvable X.values ∧
        δ.resolvent X.values = []) := by
  constructor
  · rintro ⟨ha,hr⟩
    exact ⟨ha.admissible,ha.solvable,by
      rw [← EnrichedObject.residual_values,hr]; rfl⟩
  · rintro ⟨ha,hs,hr⟩
    refine ⟨⟨ha,hs,?_⟩,?_⟩
    · intro o a ho _
      obtain ⟨σ,hσ⟩ := X.literal_values_of_labels ho
      exact (resolvent_nil_iff_all_linked.mp hr) o
        (Interaction.mem_occurrences_iff.mpr
          ⟨_,Interaction.literal_eq_some.mp hσ⟩)
    · apply (labelled_values_nil_iff _).mp
      rw [EnrichedObject.residual_values,hr]

theorem enriched_scalar_transfer (he : X.values = Y.values) (δ : Interaction H) :
    (X.Accepted A δ ∧ X.residual δ = []) ↔
      (Y.Accepted A δ ∧ Y.residual δ = []) := by
  rw [enriched_scalar_iff X A δ,enriched_scalar_iff Y A δ,he]

abbrev EnrichedScalarClass :=
  {c : EnrichedExecution X A //
    LabelledClause.Variant (EnrichedExecution.residual X A c) []}

noncomputable def enrichedScalarRep (c : EnrichedScalarClass X A) : Interaction H :=
  EnrichedExecution.rep X A c.val

theorem enrichedScalarRep_nil (c : EnrichedScalarClass X A) :
    X.residual (enrichedScalarRep X A c) = [] :=
  (labelled_variant_empty_iff _).mp c.property

noncomputable def enrichedScalarMk (δ : Interaction H)
    (ha : X.Accepted A δ) (hr : X.residual δ = []) :
    EnrichedScalarClass X A :=
  ⟨EnrichedExecution.mk X A δ ha,by
    have h := EnrichedExecution.residual_mk X A δ ha
    rw [hr] at h
    exact h.symm⟩

noncomputable def enrichedScalarTransfer (he : X.values = Y.values)
    (c : EnrichedScalarClass X A) : EnrichedScalarClass Y A :=
  enrichedScalarMk Y A (enrichedScalarRep X A c)
    ((enriched_scalar_transfer X Y A he _).mp
      ⟨EnrichedExecution.rep_accepted X A c.val,enrichedScalarRep_nil X A c⟩).1
    ((enriched_scalar_transfer X Y A he _).mp
      ⟨EnrichedExecution.rep_accepted X A c.val,enrichedScalarRep_nil X A c⟩).2

theorem enrichedScalarTransfer_iso (he : X.values = Y.values)
    (c : EnrichedScalarClass X A) :
    (enrichedScalarRep X A c).Isomorphic
      (enrichedScalarRep Y A (enrichedScalarTransfer X Y A he c)) :=
  EnrichedExecution.isomorphic_rep Y A _ _

theorem enrichedScalarTransfer_inverse (he : X.values = Y.values)
    (c : EnrichedScalarClass X A) :
    enrichedScalarTransfer Y X A he.symm (enrichedScalarTransfer X Y A he c) = c := by
  apply Subtype.ext
  change EnrichedExecution.mk X A
    (enrichedScalarRep Y A (enrichedScalarTransfer X Y A he c)) _ = c.val
  rw [← EnrichedExecution.mk_rep X A c.val]
  apply (EnrichedExecution.mk_eq_mk X A).mpr
  exact (enrichedScalarTransfer_iso X Y A he c).symm

noncomputable def enrichedScalarEquiv (he : X.values = Y.values) :
    EnrichedScalarClass X A ≃ EnrichedScalarClass Y A where
  toFun := enrichedScalarTransfer X Y A he
  invFun := enrichedScalarTransfer Y X A he.symm
  left_inv := enrichedScalarTransfer_inverse X Y A he
  right_inv := enrichedScalarTransfer_inverse Y X A he.symm

/-- Exact equality of scalar measurements for arbitrary weights,
contexts and selections when the indexed values agree. -/
theorem scalar_weightedExecution_values (he : X.values = Y.values)
    (w : H → ℝ≥0∞) :
    weightedExecution X w A [] = weightedExecution Y w A [] := by
  let E := enrichedScalarEquiv X Y A he
  change (∑' c : EnrichedScalarClass X A, groupoidWeight w (enrichedScalarRep X A c)) =
    ∑' c : EnrichedScalarClass Y A, groupoidWeight w (enrichedScalarRep Y A c)
  rw [← E.tsum_eq (fun c => groupoidWeight w (enrichedScalarRep Y A c))]
  apply tsum_congr
  intro c
  obtain ⟨g⟩ := enrichedScalarTransfer_iso X Y A he c
  exact (groupoidWeight_eq (InstanceIso.ofIso g)).symm

theorem scalar_weightedExecution_erase (w : H → ℝ≥0∞) :
    weightedExecution X w A [] =
      weightedExecution (EnrichedObject.embed X.values) w A [] :=
  scalar_weightedExecution_values X _ A (EnrichedObject.embed_values _).symm w

end ScalarErasure


/-! ## CR3.X: two indexed public residuals of actual weighted hiding -/

section ScannerPublic
open ResourceInteraction ResourceScanner ResourceScanner.Split
universe u
variable {K : Type}

def scannerObject (D : Nat) : EnrichedObject (SplitSource D) ResourceScanner.Sym :=
  EnrichedObject.embed (ResourceInteraction.programme Subtype.val)

abbrev ScannerClass (D : Nat) :=
  EnrichedExecution (scannerObject D) ResourceScanner.Split.selected

noncomputable def scannerClass (D : Nat) : ScannerClass D :=
  Classical.choose (split_scanner_weighted_unique D)

theorem scannerClass_eq (D : Nat) (c : ScannerClass D) : c = scannerClass D :=
  Classical.choose_spec (split_scanner_weighted_unique D) c

noncomputable def scannerWeight (D : Nat) (w : SplitSource D → ℝ≥0∞) : ℝ≥0∞ :=
  hiddenWeight (scannerObject D) w ResourceScanner.Split.selected (scannerClass D)

private theorem scanner_list_weight_finite {I : Type u} (w : I → ℝ≥0∞)
    (hf : ∀ i, w i < ∞) (L : List I) : (L.map w).prod < ∞ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact ENNReal.mul_lt_top (hf i) ih

theorem scannerWeight_positive_finite (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    scannerWeight D w ≠ 0 ∧ scannerWeight D w < ∞ := by
  have he : scannerWeight D w =
      interactionWeight w (EnrichedExecution.rep (scannerObject D)
        ResourceScanner.Split.selected (scannerClass D)) :=
    split_scanner_hiddenWeight_product D w (scannerClass D)
  rw [he]
  unfold interactionWeight
  exact ⟨(list_weight_ne_zero _ _).mpr (fun i _ => hp i),
    scanner_list_weight_finite w hf _⟩

def scannerBroadClause (D : Nat) : Clause ResourceScanner.Sym :=
  GroundProbe.flowClause .a .b (scannerBroadPair D).1 (scannerBroadPair D).2

noncomputable def scannerPublicValues (D : Nat) : Bool → Clause ResourceScanner.Sym
  | false => scannerBroadClause D
  | true => ((scannerObject D).hide ResourceScanner.Split.selected).values (scannerClass D)

noncomputable def scannerPublicWeights (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) : Bool → ℝ≥0∞
  | false => α
  | true => scannerWeight D w

theorem scannerPublicValues_variant (D : Nat) (i : Bool) :
    Clause.Variant (scannerPublicValues D i)
      (GroundProbe.flowClause .a .b (scannerResidualPairs D i).1
        (scannerResidualPairs D i).2) := by
  cases i with
  | false => exact Clause.Variant.refl _
  | true => exact split_scanner_enriched_principal_values D (scannerClass D)

theorem scannerPublicWeights_positive_finite (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (ha : α ≠ 0) (hb : α < ∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    (∀ i, scannerPublicWeights D w α i ≠ 0) ∧
    (∀ i, scannerPublicWeights D w α i < ∞) := by
  obtain ⟨hpos,hfin⟩ := scannerWeight_positive_finite D w hp hf
  exact ⟨fun i => Bool.rec ha hpos i,fun i => Bool.rec hb hfin i⟩

/-- Actual weighted hiding with a direct broad public flow, tested
against any indexed clause context and any selection, is exactly
a two-entry ordinary presentation. Here the fine entry retains the
actual representative's item order; the variant transport to the
canonical pair is a separate step. -/
theorem scanner_public_scalar_exact (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop) :
    weightedExecution
      (((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
        ((scannerObject D).hide ResourceScanner.Split.selected)).union
        (EnrichedObject.embed C))
      (Sum.elim (Sum.elim (fun _ => α)
        (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)) c) A [] =
    weightedExecution (EnrichedObject.embed (Sum.elim (scannerPublicValues D) C))
      (Sum.elim (scannerPublicWeights D w α) c) A [] := by
  let X := ((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
    ((scannerObject D).hide ResourceScanner.Split.selected)).union
    (EnrichedObject.embed C)
  let V : (Unit ⊕ ScannerClass D) ⊕ K → ℝ≥0∞ :=
    Sum.elim (Sum.elim (fun _ => α)
      (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)) c
  let e : Bool ⊕ K → (Unit ⊕ ScannerClass D) ⊕ K :=
    Sum.elim (fun i => if i then Sum.inl (Sum.inr (scannerClass D))
      else Sum.inl (Sum.inl ())) Sum.inr
  have hi : Function.Injective e := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · cases i <;> cases j <;> simp [e] at h ⊢
    · cases i <;> simp [e] at h
    · cases j <;> simp [e] at h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  have hs : Function.Surjective e := by
    rintro ((i | j) | k)
    · cases i
      exact ⟨Sum.inl false,rfl⟩
    · exact ⟨Sum.inl true,congrArg (fun z => Sum.inl (Sum.inr z)) (scannerClass_eq D j).symm⟩
    · exact ⟨Sum.inr k,rfl⟩
  have he : ∀ i, X.values (e i) = Sum.elim (scannerPublicValues D) C i := by
    intro i
    rcases i with i | k
    · cases i <;> simp [X,e,EnrichedObject.union_values,EnrichedObject.embed_values,scannerPublicValues]
    · simp [X,e,EnrichedObject.union_values,EnrichedObject.embed_values]
  have hw : V ∘ e = Sum.elim (scannerPublicWeights D w α) c := by
    funext i
    rcases i with i | k
    · cases i <;> rfl
    · rfl
  have h := scalar_weightedExecution_zero_extension e
    (Sum.elim (scannerPublicValues D) C) X.values A he hi V
    (fun j hj => False.elim (hj (hs j)))
  rw [hw] at h
  exact (scalar_weightedExecution_erase X A V).trans h.symm


/-- Staging of the actual scanner source in a public context.
The context must avoid the hidden interface, and the final selection
must include it, as required by weighted hiding adequacy. The
context index universe here is Type, the scanner source universe. -/
theorem scanner_source_scalar_exact {L : Type} (D : Nat)
    (w : SplitSource D → ℝ≥0∞) (α : ℝ≥0∞)
    (C : L → Clause ResourceScanner.Sym) (c : L → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop)
    (hA : ∀ s, ResourceScanner.Split.selected s → A s)
    (hW : ((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
      (EnrichedObject.embed C)).Avoids ResourceScanner.Split.selected) :
    weightedExecution
      (((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
        (EnrichedObject.embed C)).union (scannerObject D))
      (Sum.elim (Sum.elim (fun _ => α) c) w) A [] =
    weightedExecution (EnrichedObject.embed (Sum.elim (scannerPublicValues D) C))
      (Sum.elim (scannerPublicWeights D w α) c) A [] := by
  let W := (EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
    (EnrichedObject.embed C)
  let X := W.union ((scannerObject D).hide ResourceScanner.Split.selected)
  let V : (Unit ⊕ L) ⊕ ScannerClass D → ℝ≥0∞ :=
    Sum.elim (Sum.elim (fun _ => α) c)
      (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)
  have hstage := weightedExecution_union_hide (X := scannerObject D) (W := W)
    hA hW w (Sum.elim (fun _ => α) c) []
  let e : Bool ⊕ L → (Unit ⊕ L) ⊕ ScannerClass D :=
    Sum.elim (fun i => if i then Sum.inr (scannerClass D)
      else Sum.inl (Sum.inl ())) (fun k => Sum.inl (Sum.inr k))
  have hi : Function.Injective e := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · cases i <;> cases j <;> simp [e] at h ⊢
    · cases i <;> simp [e] at h
    · cases j <;> simp [e] at h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj h))
  have hs : Function.Surjective e := by
    rintro ((i | k) | j)
    · cases i
      exact ⟨Sum.inl false,rfl⟩
    · exact ⟨Sum.inr k,rfl⟩
    · exact ⟨Sum.inl true,congrArg Sum.inr (scannerClass_eq D j).symm⟩
  have he : ∀ i, X.values (e i) = Sum.elim (scannerPublicValues D) C i := by
    intro i
    rcases i with i | k
    · cases i <;> simp [X,W,e,EnrichedObject.union_values,EnrichedObject.embed_values,
        scannerPublicValues]
    · simp [X,W,e,EnrichedObject.union_values,EnrichedObject.embed_values]
  have hw : V ∘ e = Sum.elim (scannerPublicWeights D w α) c := by
    funext i
    rcases i with i | k
    · cases i <;> rfl
    · rfl
  have h := scalar_weightedExecution_zero_extension e
    (Sum.elim (scannerPublicValues D) C) X.values A he hi V
    (fun j hj => False.elim (hj (hs j)))
  rw [hw] at h
  exact hstage.symm.trans ((scalar_weightedExecution_erase X A V).trans h.symm)

end ScannerPublic


/-! ## CR3.Y: weighted transport along clause variants

Use the core's certified clause-renaming correspondence, which
moves literal positions and variables together. The additional
quantitative obligation is preservation of automorphism cardinality.
-/
section WeightedVariants
universe u
variable {H : Type u}
variable {P Q : H → Clause Symbol} (R : ∀ i, Clause.Renaming (P i) (Q i))
variable {A : Symbol → Prop}

theorem movePositions_autCard_le {δ : Interaction H}
    (ha : δ.Admissible P A) :
    InstanceIso.autCard δ ≤
      InstanceIso.autCard (δ.movePositions (Interaction.Renamings.pos R)) := by
  let γ := δ.movePositions (Interaction.Renamings.pos R)
  let hδ := linksAtInstances_of_admissible ha
  let F : InstanceIso δ δ → InstanceIso γ γ := fun f =>
    InstanceIso.ofIso ((f.toIso hδ hδ).movePositions _
      (fun _ => ha.inst_lt_of_mem_endpoints) (fun _ => ha.inst_lt_of_mem_endpoints))
  apply Nat.card_le_card_of_injective F
  intro f g h
  apply InstanceIso.ext
  apply Equiv.ext
  intro n
  apply Fin.ext
  have he := congrArg (fun z : InstanceIso γ γ =>
    (z.toEquiv ⟨n.val,n.isLt⟩).val) h
  change ((f.toIso hδ hδ).toFun n.val) = ((g.toIso hδ hδ).toFun n.val) at he
  rw [InstanceIso.toIso_toFun_of_lt f hδ hδ n.isLt,
    InstanceIso.toIso_toFun_of_lt g hδ hδ n.isLt] at he
  exact he

theorem movePositions_autCard_eq {δ : Interaction H}
    (ha : δ.Admissible P A) :
    InstanceIso.autCard (δ.movePositions (Interaction.Renamings.pos R)) =
      InstanceIso.autCard δ := by
  apply le_antisymm
  · have h := movePositions_autCard_le (fun i => (R i).symm)
      (Interaction.admissible_movePositions R ha)
    rw [Interaction.movePositions_symm_movePositions R δ] at h
    exact h
  · exact movePositions_autCard_le R ha

theorem movePositions_groupoidWeight (w : H → ℝ≥0∞) {δ : Interaction H}
    (ha : δ.Admissible P A) :
    groupoidWeight w (δ.movePositions (Interaction.Renamings.pos R)) =
      groupoidWeight w δ := by
  simp only [groupoidWeight,movePositions_autCard_eq R ha,interactionWeight,
    Interaction.movePositions_instances]

variable [DecidableEq Symbol]

/-- The scalar subfibre transports through the existing core
correspondence, including arbitrary permutations of clause items. -/
noncomputable def scalarRename (c : ScalarClass P A) : ScalarClass Q A := by
  let δ := scalarRep P A c
  let F := Execution.Correspondence.ofRenaming R A .maximal
  have ha := EnrichedObject.accepted_embed.mp (EnrichedExecution.rep_accepted _ A c.val)
  have hb := F.accepted_toFun δ ha
  have hn : δ.resolvent P = [] := by
    rw [← EnrichedObject.residual_embed_values,scalarRep_nil P A c]
    rfl
  have hv := F.resolvent_toFun δ ha
  rw [hn] at hv
  have hr : (F.toFun δ).resolvent Q = [] := by
    obtain ⟨σ,hσ⟩ := hv.1
    have hl := hσ.length_eq
    simpa [Clause.subst] using hl
  exact scalarMk Q A (F.toFun δ) (EnrichedObject.accepted_embed.mpr hb)
    ((labelled_values_nil_iff _).mp (by rw [EnrichedObject.residual_embed_values,hr]))

theorem scalarRename_iso (c : ScalarClass P A) :
    ((scalarRep P A c).movePositions (Interaction.Renamings.pos R)).Isomorphic
      (scalarRep Q A (scalarRename R c)) :=
  EnrichedExecution.isomorphic_rep _ A _ _

theorem scalarRename_inverse (c : ScalarClass P A) :
    scalarRename (fun i => (R i).symm) (scalarRename R c) = c := by
  let F := Execution.Correspondence.ofRenaming R A .maximal
  let δ := scalarRep P A c
  let γ := scalarRep Q A (scalarRename R c)
  have ha := EnrichedObject.accepted_embed.mp (EnrichedExecution.rep_accepted _ A c.val)
  have hb := EnrichedObject.accepted_embed.mp
    (EnrichedExecution.rep_accepted _ A (scalarRename R c).val)
  have hi : (F.toFun δ).Isomorphic γ := scalarRename_iso R c
  have h := F.isomorphic_invFun _ _ (F.accepted_toFun δ ha) hb hi
  have he : (F.invFun γ).Isomorphic δ := h.symm.trans (F.invFun_toFun δ ha)
  apply Subtype.ext
  change EnrichedExecution.mk (EnrichedObject.embed P) A (F.invFun γ) _ = c.val
  rw [← EnrichedExecution.mk_rep (EnrichedObject.embed P) A c.val]
  exact (EnrichedExecution.mk_eq_mk _ A).mpr he

include R in
/-- A clause variant, including literal permutations, preserves
the complete scalar sum, not only the existence of scalar classes. -/
theorem scalar_weightedExecution_renamings (w : H → ℝ≥0∞) :
    weightedExecution (EnrichedObject.embed P) w A [] =
      weightedExecution (EnrichedObject.embed Q) w A [] := by
  let E : ScalarClass P A ≃ ScalarClass Q A :=
    { toFun := scalarRename R
      invFun := scalarRename (fun i => (R i).symm)
      left_inv := scalarRename_inverse R
      right_inv := by
        intro c
        -- Applying the inverse correspondence twice restores the
        -- original position map and variable renaming.
        have h := scalarRename_inverse (fun i => (R i).symm) c
        exact h }
  change (∑' c : ScalarClass P A, groupoidWeight w (scalarRep P A c)) =
    ∑' c : ScalarClass Q A, groupoidWeight w (scalarRep Q A c)
  rw [← E.tsum_eq (fun c => groupoidWeight w (scalarRep Q A c))]
  apply tsum_congr
  intro c
  obtain ⟨g⟩ := scalarRename_iso R c
  have ha := EnrichedObject.accepted_embed.mp (EnrichedExecution.rep_accepted _ A c.val)
  exact ((groupoidWeight_eq (InstanceIso.ofIso g)).trans
    (movePositions_groupoidWeight R w ha.admissible)).symm

theorem scalar_weightedExecution_variants (hv : ∀ i, Clause.Variant (P i) (Q i))
    (w : H → ℝ≥0∞) :
    weightedExecution (EnrichedObject.embed P) w A [] =
      weightedExecution (EnrichedObject.embed Q) w A [] :=
  scalar_weightedExecution_renamings (fun i => Classical.choice (hv i).renaming) w

end WeightedVariants


/-! ## CR3.Z: canonical weighted public presentation and rank -/
section ScannerCanonical
open ResourceInteraction ResourceScanner ResourceScanner.Split
variable {K : Type}

/-- The two actual public residual values can be replaced by the
canonical broad and fine patterns even if the chosen representative
lists the literal positions in the opposite order. -/
theorem scanner_public_canonical (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop) :
    weightedExecution (EnrichedObject.embed (Sum.elim (scannerPublicValues D) C))
      (Sum.elim (scannerPublicWeights D w α) c) A [] =
    contextualScalar .a .b (scannerResidualPairs D) (scannerPublicWeights D w α) C c A := by
  unfold contextualScalar
  apply scalar_weightedExecution_variants
  intro i
  cases i with
  | inl i => exact scannerPublicValues_variant D i
  | inr k => exact Clause.Variant.refl _

theorem scanner_hidden_canonical (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop) :
    weightedExecution
      (((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
        ((scannerObject D).hide ResourceScanner.Split.selected)).union
        (EnrichedObject.embed C))
      (Sum.elim (Sum.elim (fun _ => α)
        (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)) c) A [] =
    contextualScalar .a .b (scannerResidualPairs D) (scannerPublicWeights D w α) C c A :=
  (scanner_public_scalar_exact D w α C c A).trans (scanner_public_canonical D w α C c A)

theorem scanner_source_canonical (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop)
    (hA : ∀ s, ResourceScanner.Split.selected s → A s)
    (hW : ((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
      (EnrichedObject.embed C)).Avoids ResourceScanner.Split.selected) :
    weightedExecution
      (((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
        (EnrichedObject.embed C)).union (scannerObject D))
      (Sum.elim (Sum.elim (fun _ => α) c) w) A [] =
    contextualScalar .a .b (scannerResidualPairs D) (scannerPublicWeights D w α) C c A :=
  (scanner_source_scalar_exact D w α C c A hA hW).trans
    (scanner_public_canonical D w α C c A)

/-- Rank of the canonical residual family with the weights of the hidden
programme, for finite positive source and broad weights. The actual
observational lower bound is transferred separately below. -/
theorem scanner_hidden_rank_gap (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (ha : α ≠ 0) (hb : α < ∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    focusRank .finite leftHoles (scannerResidualPairs D) (scannerPublicWeights D w α) 0 = 2^D ∧
    focusRank .goi leftHoles (scannerResidualPairs D) (scannerPublicWeights D w α) 0 = 2^D ∧
    focusRank .unit leftHoles (scannerResidualPairs D) (scannerPublicWeights D w α) 0 = 2^D ∧
    focusRank .unit leftHoles (scannerResidualPairs D) (scannerPublicWeights D w α) 1 = 1 := by
  obtain ⟨hpos,hfin⟩ := scannerPublicWeights_positive_finite D w α ha hb hp hf
  exact scanner_residual_focus_ranks D _ hpos hfin


/-- Any finite flat presentation observationally equivalent to the
actual hidden weighted scanner (including its broad flow) needs at
least 2^D left holes. The observation hypothesis quantifies over
actual contexts, not just the two canonical residual pairs. A
competitor may also supply a nonnegative scalar offset. -/
theorem scanner_hidden_presentation_rank_lower_bound {J : Type} [Fintype J]
    (fresh : FreshSupply ResourceScanner.Sym) (focus : ScalarFocus)
    (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (ha : α ≠ 0) (hb : α < ∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞)
    (Q : J → GroundProbe.Pair ResourceScanner.Sym) (v : J → ℝ≥0∞) (q : ℝ≥0∞)
    (h : ∀ (L : Type) (C : L → Clause ResourceScanner.Sym)
        (c : L → ℝ≥0∞) (A : ResourceScanner.Sym → Prop),
      focus.observes (weightedExecution
        (((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
          ((scannerObject D).hide ResourceScanner.Split.selected)).union
          (EnrichedObject.embed C))
        (Sum.elim (Sum.elim (fun _ => α)
          (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)) c) A []) ↔
      focus.observes (contextualScalar .a .b Q v C c A + q)) :
    2 ^ D ≤ presentationRank leftHoles (fun j => pack (Q j)) := by
  have he : FocusEquivalent focus .a .b (scannerResidualPairs D) Q
      (scannerPublicWeights D w α) v 0 q := by
    intro L C c A
    rw [add_zero, ← scanner_hidden_canonical D w α C c A]
    exact h L C c A
  have hr := focusRank_minimal fresh (by decide : ResourceScanner.Sym.a ≠ .b)
    focus leftHoles leftHoles_variant (scannerResidualPairs D) Q
    (scannerPublicWeights D w α) v 0 q he
  obtain ⟨hfin, hgoi, hunit, _⟩ := scanner_hidden_rank_gap D w α ha hb hp hf
  cases focus with
  | finite => simpa only [hfin] using hr
  | goi => simpa only [hgoi] using hr
  | unit => simpa only [hunit] using hr

end ScannerCanonical


/-! ## CR3.AA: exact index comparison with the two original operands -/
section ScannerOperands
open ResourceInteraction ResourceScanner ResourceScanner.Split

abbrev ScannerFIndex (D : Nat) := {f : Flow ResourceScanner.Sym // f ∈ F D}
abbrev ScannerGIndex (D : Nat) := {f : Flow ResourceScanner.Sym // f ∈ G D}

theorem scanner_F_output (D : Nat) (f : Flow ResourceScanner.Sym) (hf : f ∈ F D) :
    f.output = .p := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have hp : g.output = .p := of_decide_eq_true (List.mem_filter.mp hg).2
  unfold splitFlow
  split <;> exact hp

theorem scanner_F_G_disjoint (D : Nat) (f : Flow ResourceScanner.Sym)
    (hf : f ∈ F D) (hg : f ∈ G D) : False := by
  have hp := scanner_F_output D f hf
  simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl <;> cases hp

def scannerOperandIndex (D : Nat) :
    ScannerFIndex D ⊕ ScannerGIndex D → SplitSource D
  | .inl f => ⟨f.val,List.mem_append_left _ f.property⟩
  | .inr g => ⟨g.val,List.mem_append_right _ g.property⟩

theorem scannerOperandIndex_injective (D : Nat) :
    Function.Injective (scannerOperandIndex D) := by
  intro i j h
  rcases i with f | g <;> rcases j with f' | g'
  · have he : f.val = f'.val := congrArg (fun x : SplitSource D => x.val) h
    have hh : f = f' := Subtype.ext he
    exact congrArg Sum.inl hh
  · have he : f.val = g'.val := congrArg (fun x : SplitSource D => x.val) h
    exact False.elim (scanner_F_G_disjoint D f.val f.property (by rw [he]; exact g'.property))
  · have he : g.val = f'.val := congrArg (fun x : SplitSource D => x.val) h
    exact False.elim (scanner_F_G_disjoint D g.val (by rw [he]; exact f'.property) g.property)
  · have he : g.val = g'.val := congrArg (fun x : SplitSource D => x.val) h
    have hh : g = g' := Subtype.ext he
    exact congrArg Sum.inr hh

theorem scannerOperandIndex_surjective (D : Nat) :
    Function.Surjective (scannerOperandIndex D) := by
  intro f
  rcases List.mem_append.mp f.property with hf | hg
  · exact ⟨Sum.inl ⟨f.val,hf⟩,Subtype.ext rfl⟩
  · exact ⟨Sum.inr ⟨f.val,hg⟩,Subtype.ext rfl⟩

noncomputable def scannerOperandEquiv (D : Nat) :
    ScannerFIndex D ⊕ ScannerGIndex D ≃ SplitSource D :=
  Equiv.ofBijective (scannerOperandIndex D)
    ⟨scannerOperandIndex_injective D,scannerOperandIndex_surjective D⟩

def scannerOperandProgramme (D : Nat) :
    ScannerFIndex D ⊕ ScannerGIndex D → Clause ResourceScanner.Sym :=
  Sum.elim (ResourceInteraction.programme Subtype.val)
    (ResourceInteraction.programme Subtype.val)

noncomputable def scannerOperandWeights (D : Nat)
    (wF : ScannerFIndex D → ℝ≥0∞) (wG : ScannerGIndex D → ℝ≥0∞) :
    SplitSource D → ℝ≥0∞ :=
  Sum.elim wF wG ∘ (scannerOperandEquiv D).symm

/-- No multiplicities are lost by passing from the disjoint operand
indices to the combined subtype. Unlike the ground-support proof,
this is exact for arbitrary nonnegative indexed weights. -/
theorem scanner_operands_scalar_exact {K : Type} (D : Nat)
    (wF : ScannerFIndex D → ℝ≥0∞) (wG : ScannerGIndex D → ℝ≥0∞)
    (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop) :
    weightedExecution (EnrichedObject.embed (Sum.elim C (scannerOperandProgramme D)))
      (Sum.elim c (Sum.elim wF wG)) A [] =
    weightedExecution (EnrichedObject.embed (Sum.elim C
      (ResourceInteraction.programme (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))))
      (Sum.elim c (scannerOperandWeights D wF wG)) A [] := by
  let e := Equiv.sumCongr (Equiv.refl K) (scannerOperandEquiv D)
  let P := Sum.elim C (scannerOperandProgramme D)
  let Q := Sum.elim C
    (ResourceInteraction.programme (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))
  let V := Sum.elim c (scannerOperandWeights D wF wG)
  have he : ∀ i, Q (e i) = P i := by
    rintro (k | (f | g)) <;> rfl
  have hw : V ∘ e = Sum.elim c (Sum.elim wF wG) := by
    funext i
    rcases i with k | j
    · rfl
    · change (Sum.elim wF wG) ((scannerOperandEquiv D).symm
        (scannerOperandEquiv D j)) = (Sum.elim wF wG) j
      rw [Equiv.symm_apply_apply]
  have h := scalar_weightedExecution_zero_extension e P Q A he e.injective V
    (fun j hj => False.elim (hj (e.surjective j)))
  rw [hw] at h
  exact h

/-- The original split operands, with independent indexed weights,
have precisely the canonical scalar output after adding the broad
flow and hiding the private interface in compatible contexts. -/
theorem scanner_operands_canonical {K : Type} (D : Nat)
    (wF : ScannerFIndex D → ℝ≥0∞) (wG : ScannerGIndex D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop)
    (hA : ∀ s, ResourceScanner.Split.selected s → A s)
    (hW : ((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
      (EnrichedObject.embed C)).Avoids ResourceScanner.Split.selected) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (Sum.elim (fun _ : Unit => scannerBroadClause D) C)
        (scannerOperandProgramme D)))
      (Sum.elim (Sum.elim (fun _ => α) c) (Sum.elim wF wG)) A [] =
    contextualScalar .a .b (scannerResidualPairs D)
      (scannerPublicWeights D (scannerOperandWeights D wF wG) α) C c A := by
  have he := scanner_operands_scalar_exact D wF wG
    (Sum.elim (fun _ : Unit => scannerBroadClause D) C) (Sum.elim (fun _ => α) c) A
  have hs := scanner_source_canonical D (scannerOperandWeights D wF wG) α C c A hA hW
  unfold scannerObject at hs
  rw [← EnrichedObject.embed_union,← EnrichedObject.embed_union] at hs
  exact he.trans hs

theorem scanner_operandWeights_positive_finite (D : Nat)
    (wF : ScannerFIndex D → ℝ≥0∞) (wG : ScannerGIndex D → ℝ≥0∞)
    (hpF : ∀ i, wF i ≠ 0) (hfF : ∀ i, wF i < ∞)
    (hpG : ∀ i, wG i ≠ 0) (hfG : ∀ i, wG i < ∞) :
    (∀ i, scannerOperandWeights D wF wG i ≠ 0) ∧
    (∀ i, scannerOperandWeights D wF wG i < ∞) := by
  constructor <;> intro i <;> simp only [scannerOperandWeights, Function.comp_apply]
  · cases (scannerOperandEquiv D).symm i with
    | inl f => exact hpF f
    | inr g => exact hpG g
  · cases (scannerOperandEquiv D).symm i with
    | inl f => exact hfF f
    | inr g => exact hfG g

end ScannerOperands

end QuantitativeZeta
end Contraction
