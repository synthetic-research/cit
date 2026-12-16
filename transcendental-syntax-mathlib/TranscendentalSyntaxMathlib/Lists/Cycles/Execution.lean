import TranscendentalSyntaxMathlib.Lists.Cycles.Words
import TranscendentalSyntaxMathlib.Lists.Translation.Execution
import TranscendentalSyntax.Execution.Invariance

/-!
# Rooted words in the existing execution

Connect the finite cyclic-word fibre with the existing quotient of
accepted interactions. The class degree, weight and automorphism
cardinality are the existing Family quantities. No new weighted
execution is defined here.
-/
namespace Contraction
namespace CyclicWord

open TranscendentalSyntax
open TranscendentalSyntax.CyclicWord

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- Words whose canonical interaction is accepted for closure. -/
def AcceptedWord (P : ι → Clause Symbol) (A : Symbol → Prop) :=
  {w : List ι // (interaction w).Accepted P A .closed}

/-- The existing execution class of an accepted rooted word. -/
def wordClass (P : ι → Clause Symbol) (A : Symbol → Prop)
    (w : AcceptedWord P A) : Execution P A .closed :=
  Execution.mk P A .closed (interaction w.val) w.property

theorem wordClass_eq_iff (P : ι → Clause Symbol) (A : Symbol → Prop)
    (w z : AcceptedWord P A) :
    wordClass P A w = wordClass P A z ↔
      TranscendentalSyntax.Interaction.Isomorphic (interaction w.val) (interaction z.val) :=
  Execution.mk_eq_mk_iff w.property z.property

/-- All accepted classes of the indexed two-literal family have
a rooted-word representative. -/
theorem wordClass_surjective (p : Symbol) (R : ι → Term Symbol × Term Symbol)
    (A : Symbol → Prop) (hp : A p) :
    Function.Surjective (wordClass (programme p R) A) := by
  intro κ
  obtain ⟨w, _, hw, hs, hi⟩ :=
    classified_local p R hp (Execution.rep_accepted (programme p R) A .closed κ)
  have ha := (accepted_iff_local p R w A hp).mpr ⟨hw, hs⟩
  refine ⟨⟨w, ha⟩, ?_⟩
  have he := (Execution.mk_eq_mk_iff ha
    (Execution.rep_accepted (programme p R) A .closed κ)).mpr hi
  exact he.trans (Execution.mk_out (programme p R) A .closed κ)

/-- Every word in the rooted orbit is accepted if the original is.
This uses the core's acceptance transport, not a new acceptance test. -/
private theorem orbit_accepted (P : ι → Clause Symbol) (A : Symbol → Prop)
    (w : AcceptedWord P A) (z : RootedOrbit w.val) :
    (interaction z.val).Accepted P A .closed := by
  obtain ⟨e⟩ := z.property
  apply e.accepted w.property (endpoints_nodup z.val)
  intro o ho
  obtain ⟨l, hl, he⟩ := TranscendentalSyntax.Interaction.mem_endpoints.mp ho
  obtain ⟨h₁, h₂⟩ := linksAtInstances z.val l hl
  rcases he with rfl | rfl
  · exact h₁
  · exact h₂

/-- The fibre of the map to the existing execution quotient. -/
def ClassFibre (P : ι → Clause Symbol) (A : Symbol → Prop) (w : AcceptedWord P A) :=
  {z : AcceptedWord P A // wordClass P A z = wordClass P A w}

/-- The rooted orbit is exactly the fibre of the actual class map. -/
def orbitFibreEquiv (P : ι → Clause Symbol) (A : Symbol → Prop)
    (w : AcceptedWord P A) : RootedOrbit w.val ≃ ClassFibre P A w where
  toFun z := ⟨⟨z.val, orbit_accepted P A w z⟩,
    (wordClass_eq_iff P A _ _).mpr z.property.symm⟩
  invFun z := ⟨z.val.val, ((wordClass_eq_iff P A z.val w).mp z.property).symm⟩
  left_inv _z := Subtype.ext rfl
  right_inv _z := Subtype.ext (Subtype.ext rfl)

variable {k : Type*}

/-- The existing class weight is the product of the word's indexed weights. -/
theorem classWeight_word [CommMonoid k] (P : Family k Symbol ι) (A : Set Symbol)
    (w : AcceptedWord P.clause (· ∈ A)) :
    P.classWeight A (wordClass P.clause (· ∈ A) w) = (w.val.map P.weight).prod :=
  Family.classWeight_mk (P := P) (A := A) w.property

/-- The existing class degree is the sum of the word's indexed degrees. -/
theorem classDegree_word (P : Family k Symbol ι) (A : Set Symbol)
    (w : AcceptedWord P.clause (· ∈ A)) :
    P.classDegree A (wordClass P.clause (· ∈ A) w) = (w.val.map P.degree).sum :=
  Family.classDegree_mk (P := P) (A := A) w.property

/-- The existing class symmetry cardinality is the word's automorphism cardinality. -/
theorem classAutCard_word (P : Family k Symbol ι) (A : Set Symbol)
    (w : AcceptedWord P.clause (· ∈ A)) :
    P.classAutCard A (wordClass P.clause (· ∈ A) w) =
      InstanceIso.autCard (interaction w.val) :=
  Family.classAutCard_mk (P := P) (A := A) w.property

/-- The actual execution class fibre has cardinality n / |Aut|. -/
theorem card_classFibre_mul (P : Family k Symbol ι) (A : Set Symbol)
    (w : AcceptedWord P.clause (· ∈ A)) :
    Nat.card (ClassFibre P.clause (· ∈ A) w) *
      P.classAutCard A (wordClass P.clause (· ∈ A) w) = w.val.length := by
  have hn : 0 < w.val.length := List.length_pos_iff.mpr w.property.admissible.nonempty
  rw [← Nat.card_congr (orbitFibreEquiv P.clause (· ∈ A) w), classAutCard_word]
  exact card_rootedOrbit_mul_autCard w.val hn

/-- The contribution of one existing class equals its rooted
multiplicity times its indexed word weight divided by the word length.
This is the per-class harmonic identity, before any sum over classes. -/
theorem classWeight_div_autCard [Field k] [CharZero k] (P : Family k Symbol ι)
    (A : Set Symbol) (w : AcceptedWord P.clause (· ∈ A)) :
    P.classWeight A (wordClass P.clause (· ∈ A) w) /
        (P.classAutCard A (wordClass P.clause (· ∈ A) w) : k) =
      (Nat.card (ClassFibre P.clause (· ∈ A) w) : k) *
        (w.val.map P.weight).prod / (w.val.length : k) := by
  have hn : 0 < w.val.length := List.length_pos_iff.mpr w.property.admissible.nonempty
  have ha : (P.classAutCard A (wordClass P.clause (· ∈ A) w) : k) ≠ 0 := by
    rw [classAutCard_word]
    exact Nat.cast_ne_zero.mpr (InstanceIso.autCard_pos _).ne'
  have hlen : (w.val.length : k) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc := congrArg (fun n : Nat => (n : k)) (card_classFibre_mul P A w)
  rw [Nat.cast_mul] at hc
  rw [classWeight_word]
  apply (div_eq_div_iff ha hlen).mpr
  rw [← hc]
  ac_rfl

/-! ## Fixed length and scalar residuals -/

/-- A closed interaction in the selected-port two-literal fragment has
no unlinked items, so its original resolvent is the empty clause. -/
theorem resolvent_eq_nil [DecidableEq Symbol] (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (A : Symbol → Prop) (hp : A p)
    {δ : TranscendentalSyntax.Interaction ι}
    (h : δ.Accepted (programme p R) A .closed) :
    δ.resolvent (programme p R) = [] := by
  have hu : δ.unlinked (programme p R) = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun o ho => ?_
    obtain ⟨hm, hne⟩ := TranscendentalSyntax.Interaction.mem_unlinked.mp ho
    obtain ⟨i, hi, hpos⟩ := TranscendentalSyntax.Interaction.mem_occurrences.mp hm
    have hk : o.pos < 2 := by simpa [programme] using hpos
    rcases o with ⟨j, b⟩
    change b < 2 at hk
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · apply hne
      exact h.complete _ ⟨.neg, p, (R i).1⟩
        (by simp [TranscendentalSyntax.Interaction.literal,
          TranscendentalSyntax.Interaction.item, programme, hi]) hp
    · apply hne
      exact h.complete _ ⟨.pos, p, (R i).2⟩
        (by simp [TranscendentalSyntax.Interaction.literal,
          TranscendentalSyntax.Interaction.item, programme, hi]) hp
  simp [TranscendentalSyntax.Interaction.resolvent,
    TranscendentalSyntax.Interaction.resolventWith, hu]

/-- For unit source degrees the existing class degree is word length. -/
theorem classDegree_eq_length (P : Family k Symbol ι) (A : Set Symbol)
    (hd : ∀ i, P.degree i = 1) (w : AcceptedWord P.clause (· ∈ A)) :
    P.classDegree A (wordClass P.clause (· ∈ A) w) = w.val.length := by
  rw [classDegree_word]
  have hh : ∀ l : List ι, (l.map P.degree).sum = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp [hd, ih, Nat.add_comm]
  exact hh w.val

/-- Finitely many accepted words have a fixed length over a finite
index type. The proof counts indexed lists rather than substitutions. -/
private theorem finite_lengthWords [Finite ι] (P : ι → Clause Symbol)
    (A : Symbol → Prop) (n : Nat) :
    {w : AcceptedWord P A | w.val.length = n}.Finite := by
  classical
  have hf : (Set.range (List.ofFn : (Fin n → ι) → List ι)).Finite := Set.finite_range _
  refine (hf.preimage (f := fun w : AcceptedWord P A => w.val)
    (fun _ _ _ _ h => Subtype.ext h)).subset ?_
  intro w hw
  change ∃ f : Fin n → ι, List.ofFn f = w.val
  have hlen : w.val.length = n := hw
  rw [← hlen]
  exact ⟨w.val.get, List.ofFn_get w.val⟩

/-- The finite set of accepted rooted words of length n. -/
noncomputable def wordsOfLength [Finite ι] (P : ι → Clause Symbol)
    (A : Symbol → Prop) (n : Nat) : Finset (AcceptedWord P A) :=
  (finite_lengthWords P A n).toFinset

theorem mem_wordsOfLength [Finite ι] (P : ι → Clause Symbol)
    (A : Symbol → Prop) (n : Nat) (w : AcceptedWord P A) :
    w ∈ wordsOfLength P A n ↔ w.val.length = n :=
  Set.Finite.mem_toFinset _

open scoped Classical in
/-- Filtering the fixed-length set by an existing execution class
retains its entire rooted fibre. -/
theorem card_filter_class [Finite ι] (P : ι → Clause Symbol) (A : Symbol → Prop)
    (n : Nat) (w : AcceptedWord P A) (hw : w.val.length = n) :
    ((wordsOfLength P A n).filter fun z => wordClass P A z = wordClass P A w).card =
      Nat.card (ClassFibre P A w) := by
  classical
  let s := (wordsOfLength P A n).filter fun z => wordClass P A z = wordClass P A w
  let e : ↥s ≃ ClassFibre P A w :=
    { toFun := fun z => ⟨z.val, (Finset.mem_filter.mp z.property).2⟩
      invFun := fun z => ⟨z.val, Finset.mem_filter.mpr ⟨
        (mem_wordsOfLength P A n z.val).mpr (by
          obtain ⟨f⟩ := (wordClass_eq_iff P A z.val w).mp z.property
          exact f.instances_length_eq.trans hw), z.property⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  change s.card = _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  exact (Fintype.card_coe s).symm

open scoped Classical in
/-- Under unit source degrees and surjectivity of the word map,
the existing degree-n classes are exactly the image of the rooted words. -/
theorem image_wordsOfLength [Finite ι] (P : Family k Symbol ι) (A : Set Symbol)
    (hd : ∀ i, P.degree i = 1)
    (hs : Function.Surjective (wordClass P.clause (· ∈ A))) (n : Nat) :
    (wordsOfLength P.clause (· ∈ A) n).image (wordClass P.clause (· ∈ A)) =
      (P.finite_classesOfDegree A n).toFinset := by
  classical
  ext κ
  rw [Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (classDegree_eq_length P A hd w).trans
      ((mem_wordsOfLength P.clause (· ∈ A) n w).mp hw)
  · intro h
    obtain ⟨w, rfl⟩ := hs κ
    exact ⟨w, (mem_wordsOfLength P.clause (· ∈ A) n w).mpr
      ((classDegree_eq_length P A hd w).symm.trans h), rfl⟩

/-- The harmonic word sum is the sum of the existing symmetry-weighted
class contributions of degree n. This is a finite algebraic identity. -/
theorem degreewise_weight [Finite ι] [Field k] [CharZero k]
    (P : Family k Symbol ι) (A : Set Symbol) (hd : ∀ i, P.degree i = 1)
    (hs : Function.Surjective (wordClass P.clause (· ∈ A))) (n : Nat) :
    (∑ κ ∈ (P.finite_classesOfDegree A n).toFinset,
      P.classWeight A κ / (P.classAutCard A κ : k)) =
      (∑ w ∈ wordsOfLength P.clause (· ∈ A) n, (w.val.map P.weight).prod) / (n : k) := by
  classical
  let s := wordsOfLength P.clause (· ∈ A) n
  let f := wordClass P.clause (· ∈ A)
  have hcomp : (∑ w ∈ s, P.classWeight A (f w)) =
      ∑ κ ∈ s.image f, ((s.filter fun z => f z = κ).card : k) * P.classWeight A κ := by
    simpa only [nsmul_eq_mul] using
      (Finset.sum_comp (fun κ => P.classWeight A κ) f (s := s))
  rw [← image_wordsOfLength P A hd hs n]
  change (∑ κ ∈ s.image f, P.classWeight A κ / (P.classAutCard A κ : k)) =
    (∑ w ∈ s, (w.val.map P.weight).prod) / (n : k)
  have hweight : (∑ w ∈ s, (w.val.map P.weight).prod) =
      ∑ w ∈ s, P.classWeight A (f w) :=
    Finset.sum_congr rfl fun w _ => (classWeight_word P A w).symm
  rw [hweight, hcomp]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hκ
  have hwlen : w.val.length = n := (mem_wordsOfLength P.clause (· ∈ A) n w).mp hw
  have hcard := card_filter_class P.clause (· ∈ A) n w hwlen
  change ((s.filter fun z => f z = f w).card) = _ at hcard
  rw [hcard, classWeight_word]
  simpa only [f, hwlen, div_eq_mul_inv, classWeight_word] using classWeight_div_autCard P A w

/-- The degree-n coefficient of the original weighted execution is
the harmonic rooted-word sum supported on the empty configuration.
No new scalar evaluation or analytic summation is assumed. -/
theorem coeff_weightedExecution_wordSum [Finite ι] [DecidableEq ι]
    [Field k] [CharZero k]
    (P : Family k Symbol ι) (A : Set Symbol) (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (hp : p ∈ A)
    (hP : P.clause = programme p R) (hd : ∀ i, P.degree i = 1) (n : Nat) :
    PowerSeries.coeff n (P.weightedExecution A) =
      ((∑ w ∈ wordsOfLength P.clause (· ∈ A) n, (w.val.map P.weight).prod) / (n : k)) •
        MonoidAlgebra.single (Configuration.mk ([] : Clause Symbol)) (1 : k) := by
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
  rw [P.coeff_weightedExecution_eq_sum A n]
  simp only [hr]
  rw [← Finset.sum_smul, degreewise_weight P A hd hs n]

/-! ## Extended nonnegative scalar evaluation -/

/-- Augmenting the existing weighted execution gives exactly the
harmonic rooted-word coefficient. -/
theorem coeff_augmented_wordSum [Finite ι] [DecidableEq ι]
    [Field k] [CharZero k]
    (P : Family k Symbol ι) (A : Set Symbol) (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (hp : p ∈ A)
    (hP : P.clause = programme p R) (hd : ∀ i, P.degree i = 1) (n : Nat) :
    PowerSeries.coeff n (seriesAugmentation (P.weightedExecution A)) =
      (∑ w ∈ wordsOfLength P.clause (· ∈ A) n, (w.val.map P.weight).prod) / (n : k) := by
  rw [seriesAugmentation, PowerSeries.coeff_map,
    coeff_weightedExecution_wordSum P A p R hp hP hd n]
  change augmentation k Symbol (_ • MonoidAlgebra.single (Configuration.mk
    ([] : Clause Symbol)) (1 : k)) = _
  rw [map_smul, augmentation_single, smul_eq_mul, mul_one]

/-- Nonnegative source weights give nonnegative rooted-word coefficients,
including the zero coefficient at length zero. -/
theorem wordSum_nonneg [Finite ι] (P : Family ℝ Symbol ι) (A : Set Symbol)
    (hw : ∀ i, 0 ≤ P.weight i) (n : Nat) :
    0 ≤ (∑ w ∈ wordsOfLength P.clause (· ∈ A) n, (w.val.map P.weight).prod) / (n : ℝ) := by
  have hprod : ∀ l : List ι, 0 ≤ (l.map P.weight).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg (hw i) ih
  exact div_nonneg (Finset.sum_nonneg fun w _ => hprod w.val) (Nat.cast_nonneg _)

/-- The existing extended scalar evaluation of hiding is the harmonic
series of accepted indexed words. The value may be infinite. This uses
valueAtOne, not evaluation of a formal power series at an element. -/
theorem valueAtOne_hide_wordSum [Finite ι]
    (P : Family ℝ Symbol ι) (A : Set Symbol) (p : Symbol)
    (R : ι → Term Symbol × Term Symbol) (hp : p ∈ A)
    (hP : P.clause = programme p R) (hd : ∀ i, P.degree i = 1) :
    valueAtOne (seriesAugmentation (hide ℝ A P.programme)) =
      ∑' n : Nat, ENNReal.ofReal
        ((∑ w ∈ wordsOfLength P.clause (· ∈ A) n, (w.val.map P.weight).prod) / (n : ℝ)) := by
  classical
  rw [P.hide_programme A, valueAtOne]
  exact tsum_congr fun n => congrArg ENNReal.ofReal
    (coeff_augmented_wordSum P A p R hp hP hd n)

end CyclicWord
end Contraction
