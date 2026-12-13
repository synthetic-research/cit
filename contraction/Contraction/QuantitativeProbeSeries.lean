import Contraction.QuantitativeLengthSum
import Contraction.QuantitativeLogSeries

/-!
# The complete reverse-probe series

The length map partitions the actual execution quotient. Each fibre
is exactly the finite image of the matching-word map. The extended-real
sum therefore needs no interchange of conditionally convergent series.
-/
namespace Contraction
namespace QuantitativeCycle

open TranscendentalSyntax
open TranscendentalSyntax.QuantitativeCycle
open GroundSemantics
open scoped ENNReal BigOperators

universe u v
variable {ι : Type u} {Symbol : Type v}
variable {a b : Symbol} {P : ι → Term Symbol × Term Symbol} {s t : Term Symbol}

noncomputable def grade (c : ProbeClass a b P s t) : ℕ :=
  (Execution.rep _ _ _ c).instances.length / 2 - 1

noncomputable def scalarSum (a b : Symbol) (P : ι → Term Symbol × Term Symbol) (s t : Term Symbol)
    (w : ι → ℝ≥0∞) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' c : ProbeClass a b P s t, groupoidWeight (fun i => i.elim q w) (Execution.rep _ _ _ c)

theorem grade_iff_length (hne : a ≠ b) (hs : GroundTerm s) (ht : GroundTerm t)
    (c : ProbeClass a b P s t) (k : ℕ) :
    grade c = k ↔ (Execution.rep _ _ _ c).instances.length = 2*(k+1) := by
  obtain ⟨n,hn,he⟩ := class_even_length hne hs ht c
  unfold grade
  rw [he]
  omega

theorem grade_image [Fintype (Matching P s t)] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (k : ℕ) :
    letI := Classical.decEq (ProbeClass a b P s t)
    ∀ c : ProbeClass a b P s t, grade c = k ↔
      c ∈ Finset.univ.image (wordClass (P := P) a b hs ht (Nat.succ_pos k)) := by
  classical
  intro c
  rw [grade_iff_length hne hs ht c k,Finset.mem_image]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := wordClass_surjective_at_length hne hs ht (Nat.succ_pos k) c h
    exact ⟨f,Finset.mem_univ _,hf⟩
  · rintro ⟨f,_,rfl⟩
    exact wordClass_length a b hs ht (Nat.succ_pos k) f

theorem scalarSum_eq_series [Fintype (Matching P s t)] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (w : ι → ℝ≥0∞) (q : ℝ≥0∞) :
    scalarSum a b P s t w q = logSeries (q * ∑ i : Matching P s t,w i.val) := by
  classical
  let C := ProbeClass a b P s t
  let W : C → ℝ≥0∞ := fun c => groupoidWeight (fun i => i.elim q w) (Execution.rep _ _ _ c)
  change (∑' c : C, W c) = _
  rw [← (Equiv.sigmaFiberEquiv (grade : C → ℕ)).tsum_eq W,ENNReal.tsum_sigma']
  unfold logSeries
  apply tsum_congr
  intro k
  let L := Finset.univ.image (wordClass (P := P) a b hs ht (Nat.succ_pos k))
  let e : {c : C // grade c=k} ≃ {c : C // c ∈ L} :=
    Equiv.subtypeEquivRight (fun c => grade_image hne hs ht k c)
  calc (∑' c : {c : C // grade c=k}, W c.val) =
      ∑' c : {c : C // c ∈ L}, W c.val := by
      exact e.tsum_eq (fun c : {c : C // c ∈ L} => W c.val)
    _ = ∑ c ∈ L, W c := by rw [tsum_fintype]; exact Finset.sum_attach L W
    _ = _ := reverse_length_sum hs ht (k+1) (Nat.succ_pos k) w q

theorem scalarSum_finite_iff [Fintype (Matching P s t)] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (w : ι → ℝ≥0∞) (q : ℝ≥0∞) :
    scalarSum a b P s t w q < ∞ ↔ q * (∑ i : Matching P s t,w i.val) < 1 := by
  rw [scalarSum_eq_series hne hs ht,logSeries_finite_iff]

theorem scalarSum_log [Fintype (Matching P s t)] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (w : ι → ℝ≥0∞) (q : ℝ≥0∞)
    (h : q * (∑ i : Matching P s t,w i.val) < 1) :
    scalarSum a b P s t w q =
      ENNReal.ofReal (-Real.log (1-(q * ∑ i : Matching P s t,w i.val).toReal)) := by
  rw [scalarSum_eq_series hne hs ht,logSeries_lt_one h]

end QuantitativeCycle
end Contraction
