import TranscendentalSyntaxMathlib.Translation.CyclicWordExecution

/-!
# Positive-degree grading of rooted cyclic words

Extend the existing unit-degree coefficient theorem without identifying
total degree with occurrence count. This module uses only the established
cyclic execution and orbit-fibre identities, not counter syntax or traces.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax
open TranscendentalSyntax.CyclicWord

universe u v
variable {ι : Type u} {Symbol : Type v} {k : Type*}

/-- Positive source degrees bound word length by total degree. -/
theorem length_le_wordDegree (degree : ι → Nat) (hd : ∀ i, 0 < degree i)
    (w : List ι) : w.length ≤ (w.map degree).sum := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hi := hd i
    omega

/-- The finite set of accepted words of total degree m, enumerated
through lengths at most m. -/
noncomputable def wordsOfDegree [Finite ι] (P : Family k Symbol ι) (A : Set Symbol)
    (m : Nat) : Finset (AcceptedWord P.clause (· ∈ A)) := by
  classical
  exact ((Finset.range (m + 1)).biUnion
    (wordsOfLength P.clause (· ∈ A))).filter
      (fun w => (w.val.map P.degree).sum = m)

theorem mem_wordsOfDegree [Finite ι] (P : Family k Symbol ι) (A : Set Symbol)
    (hd : ∀ i, 0 < P.degree i) (m : Nat) (w : AcceptedWord P.clause (· ∈ A)) :
    w ∈ wordsOfDegree P A m ↔ (w.val.map P.degree).sum = m := by
  classical
  unfold wordsOfDegree
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hl := length_le_wordDegree P.degree hd w.val
    rw [h] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨w.val.length, Finset.mem_range.mpr (by omega),
        (mem_wordsOfLength P.clause (· ∈ A) _ w).mpr rfl⟩, h⟩

open scoped Classical in
/-- Degree slices contain complete rooted fibres of the existing
execution quotient. The fibre size is the one of
`TranscendentalSyntaxMathlib/Translation/CyclicWordExecution.lean`. -/
theorem degreewise_weight_positive [Finite ι] [Field k] [CharZero k]
    (P : Family k Symbol ι) (A : Set Symbol) (hd : ∀ i, 0 < P.degree i)
    (hs : Function.Surjective (wordClass P.clause (· ∈ A))) (m : Nat) :
    (∑ κ ∈ (P.finite_classesOfDegree A m).toFinset,
      P.classWeight A κ / (P.classAutCard A κ : k)) =
    ∑ w ∈ wordsOfDegree P A m, (w.val.map P.weight).prod / (w.val.length : k) := by
  classical
  let s := wordsOfDegree P A m
  let f := wordClass P.clause (· ∈ A)
  let mass (w : AcceptedWord P.clause (· ∈ A)) : k :=
    (w.val.map P.weight).prod / (w.val.length : k)
  have himage : s.image f = (P.finite_classesOfDegree A m).toFinset := by
    ext κ
    rw [Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change P.classDegree A (f w) = m
      rw [classDegree_word P A w]
      exact (mem_wordsOfDegree P A hd m w).mp hw
    · intro h
      obtain ⟨w, rfl⟩ := hs κ
      change P.classDegree A (f w) = m at h
      rw [classDegree_word P A w] at h
      exact ⟨w, (mem_wordsOfDegree P A hd m w).mpr h, rfl⟩
  rw [← himage]
  change (∑ κ ∈ s.image f, P.classWeight A κ / (P.classAutCard A κ : k)) =
    ∑ w ∈ s, mass w
  calc
    _ = ∑ κ ∈ s.image f, ∑ z ∈ s.filter (fun z => f z = κ), mass z := by
      apply Finset.sum_congr rfl
      intro κ hκ
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hκ
      have hlen (z : AcceptedWord P.clause (· ∈ A)) (hz : f z = f w) :
          z.val.length = w.val.length := by
        obtain ⟨e⟩ := (wordClass_eq_iff P.clause (· ∈ A) z w).mp hz
        exact e.instances_length_eq
      have hfilter : s.filter (fun z => f z = f w) =
          (wordsOfLength P.clause (· ∈ A) w.val.length).filter (fun z => f z = f w) := by
        ext z
        change z ∈ (wordsOfDegree P A m).filter (fun z => f z = f w) ↔
          z ∈ (wordsOfLength P.clause (· ∈ A) w.val.length).filter (fun z => f z = f w)
        simp only [Finset.mem_filter, mem_wordsOfDegree P A hd, mem_wordsOfLength]
        constructor
        · rintro ⟨_, he⟩
          exact ⟨hlen z he, he⟩
        · rintro ⟨_, he⟩
          refine ⟨?_, he⟩
          rw [← classDegree_word P A z]
          change P.classDegree A (f z) = m
          rw [he, classDegree_word P A w]
          exact (mem_wordsOfDegree P A hd m w).mp hw
      have hcard : (s.filter (fun z => f z = f w)).card =
          Nat.card (ClassFibre P.clause (· ∈ A) w) := by
        rw [hfilter]
        exact card_filter_class P.clause (· ∈ A) w.val.length w rfl
      calc
        P.classWeight A (f w) / (P.classAutCard A (f w) : k) =
            (Nat.card (ClassFibre P.clause (· ∈ A) w) : k) * mass w := by
          rw [classWeight_div_autCard P A w]
          exact mul_div_assoc _ _ _
        _ = ∑ z ∈ s.filter (fun z => f z = f w), mass w := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ = ∑ z ∈ s.filter (fun z => f z = f w), mass z := by
          apply Finset.sum_congr rfl
          intro z hz
          have he := (Finset.mem_filter.mp hz).2
          unfold mass
          rw [← classWeight_word P A z, hlen z he]
          change _ = P.classWeight A (f z) / (w.val.length : k)
          rw [he, classWeight_word P A w]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun w hw => Finset.mem_image_of_mem f hw) mass

open scoped Classical in
/-- Partition the total-degree slice by word length. The denominator
is the length of each word, not the grading of the class. -/
theorem degreewise_weight_by_length [Finite ι] [Field k] [CharZero k]
    (P : Family k Symbol ι) (A : Set Symbol) (hd : ∀ i, 0 < P.degree i)
    (hs : Function.Surjective (wordClass P.clause (· ∈ A))) (m : Nat) :
    (∑ κ ∈ (P.finite_classesOfDegree A m).toFinset,
      P.classWeight A κ / (P.classAutCard A κ : k)) =
      ∑ n ∈ Finset.range (m + 1),
        (∑ w ∈ (wordsOfLength P.clause (· ∈ A) n).filter
          (fun w => (w.val.map P.degree).sum = m), (w.val.map P.weight).prod) / (n : k) := by
  classical
  rw [degreewise_weight_positive P A hd hs m]
  let s := wordsOfDegree P A m
  let mass (w : AcceptedWord P.clause (· ∈ A)) : k :=
    (w.val.map P.weight).prod / (w.val.length : k)
  have hmaps : ∀ w ∈ s, w.val.length ∈ Finset.range (m + 1) := by
    intro w hw
    have hl := length_le_wordDegree P.degree hd w.val
    rw [(mem_wordsOfDegree P A hd m w).mp hw] at hl
    exact Finset.mem_range.mpr (by omega)
  change (∑ w ∈ s, mass w) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps mass]
  apply Finset.sum_congr rfl
  intro n _
  have hf : s.filter (fun w => w.val.length = n) =
      (wordsOfLength P.clause (· ∈ A) n).filter
        (fun w => (w.val.map P.degree).sum = m) := by
    ext w
    change w ∈ (wordsOfDegree P A m).filter (fun w => w.val.length = n) ↔ _
    simp only [Finset.mem_filter, mem_wordsOfDegree P A hd, mem_wordsOfLength, and_comm]
  rw [hf]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  have hl := (mem_wordsOfLength P.clause (· ∈ A) n w).mp (Finset.mem_filter.mp hw).1
  simp only [mass, hl, div_eq_mul_inv]


/-- The original weighted execution, augmented at the empty
configuration, has the positive-degree harmonic rooted-word coefficient. -/
theorem coeff_augmented_wordSum_positive [Finite ι] [DecidableEq ι]
    [Field k] [CharZero k]
    (P : Family k Symbol ι) (A : Set Symbol) (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (hp : p ∈ A)
    (hP : P.clause = programme p R) (hd : ∀ i, 0 < P.degree i) (m : Nat) :
    PowerSeries.coeff m (seriesAugmentation (P.weightedExecution A)) =
      ∑ n ∈ Finset.range (m + 1),
        (∑ w ∈ (wordsOfLength P.clause (· ∈ A) n).filter
          (fun w => (w.val.map P.degree).sum = m), (w.val.map P.weight).prod) / (n : k) := by
  classical
  have hs : Function.Surjective (wordClass P.clause (· ∈ A)) := by
    rw [hP]
    exact wordClass_surjective p R (· ∈ A) hp
  have hr : ∀ κ : Execution P.clause (· ∈ A) .closed,
      Execution.resolvent P.clause (· ∈ A) .closed κ = [] := by
    intro κ
    let δ := Execution.rep P.clause (· ∈ A) .closed κ
    have ha : δ.Accepted P.clause (· ∈ A) .closed :=
      Execution.rep_accepted P.clause (· ∈ A) .closed κ
    change δ.resolvent P.clause = []
    rw [hP] at ha ⊢
    exact resolvent_eq_nil p R (· ∈ A) hp ha
  rw [seriesAugmentation, PowerSeries.coeff_map, P.coeff_weightedExecution_eq_sum A m]
  simp only [hr]
  rw [← Finset.sum_smul]
  change augmentation k Symbol (_ • MonoidAlgebra.single (Configuration.mk
    ([] : Clause Symbol)) (1 : k)) = _
  rw [map_smul, augmentation_single, smul_eq_mul, mul_one,
    degreewise_weight_by_length P A hd hs m]

end CyclicWord
end Contraction
