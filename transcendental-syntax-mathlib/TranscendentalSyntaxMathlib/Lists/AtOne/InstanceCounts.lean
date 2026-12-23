import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Weights

/-! # Counts of instances under isomorphisms and covers -/

namespace Contraction.AtOne

open TranscendentalSyntax

universe u v

/-! ## Counting instances -/

section Counting

theorem prod_map_ite_countP {α M : Type*} [CommMonoid M] (p : α → Bool) (x : M) :
    ∀ l : List α, (l.map fun i => if p i then x else 1).prod = x ^ l.countP p
  | [] => by simp
  | i :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_ite_countP p x l, List.countP_cons]
    cases p i <;> simp [pow_succ, mul_comm]

theorem two_le_countP {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {m m' : ℕ} (hm : m < l.length) (hm' : m' < l.length), m ≠ m' →
      p l[m] → p l[m'] → 2 ≤ l.countP p
  | [], _, _, hm, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, _, hne, _, _ => absurd rfl hne
  | i :: l, 0, m' + 1, _, hm', _, hp, hp' => by
    simp only [List.getElem_cons_zero] at hp
    simp only [List.getElem_cons_succ] at hp'
    have hm'' : m' < l.length := by simpa using hm'
    have h := List.countP_pos_iff.2 ⟨l[m'], List.getElem_mem hm'', hp'⟩
    rw [List.countP_cons]
    simp only [hp, ite_true]
    omega
  | i :: l, m + 1, 0, hm, _, _, hp, hp' => by
    simp only [List.getElem_cons_succ] at hp
    simp only [List.getElem_cons_zero] at hp'
    have hm'' : m < l.length := by simpa using hm
    have h := List.countP_pos_iff.2 ⟨l[m], List.getElem_mem hm'', hp⟩
    rw [List.countP_cons]
    simp only [hp', ite_true]
    omega
  | i :: l, m + 1, m' + 1, hm, hm', hne, hp, hp' => by
    simp only [List.getElem_cons_succ] at hp hp'
    have h := two_le_countP (l := l) (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hm')
      (fun e => hne (by rw [e])) hp hp'
    rw [List.countP_cons]
    omega

theorem exists_two_of_two_le_countP {α : Type*} {p : α → Bool} :
    ∀ {l : List α}, 2 ≤ l.countP p →
      ∃ (m m' : ℕ) (hm : m < l.length) (hm' : m' < l.length), m ≠ m' ∧ p l[m] ∧ p l[m']
  | [], h => by simp at h
  | i :: l, h => by
    rw [List.countP_cons] at h
    by_cases hi : p i
    · simp only [hi, ite_true] at h
      obtain ⟨y, hy, hpy⟩ := List.countP_pos_iff.1 (by omega : 0 < l.countP p)
      obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hy
      exact ⟨0, m' + 1, by simp, by simp [hm'], by omega, by simpa using hi,
        by simpa using hpy⟩
    · simp only [hi, Bool.false_eq_true, ite_false] at h
      obtain ⟨m, m', hm, hm', hne, hp, hp'⟩ :=
        exists_two_of_two_le_countP (l := l) (by omega)
      exact ⟨m + 1, m' + 1, by simp [hm], by simp [hm'], by omega, by simpa using hp,
        by simpa using hp'⟩

variable {ι : Type v}

/-- Isomorphic interactions have as many instances of each kind. -/
theorem countP_instances_eq (p : ι → Bool) {δ δ' : TranscendentalSyntax.Interaction ι}
    (f : InstanceIso δ δ') : δ'.instances.countP p = δ.instances.countP p := by
  have h := f.prod_map_instances (M := ℕ) fun i => if p i then 2 else 1
  rw [prod_map_ite_countP, prod_map_ite_countP] at h
  exact Nat.pow_right_injective (le_refl 2) h

/-- The cover of degree `n` has `n` times as many instances of each kind. -/
theorem countP_cover (p : ι → Bool) (δ : TranscendentalSyntax.Interaction ι) (l₀ : Link)
    (n : ℕ) : (δ.cover l₀ n).instances.countP p = n * δ.instances.countP p := by
  simp only [TranscendentalSyntax.Interaction.cover, List.countP_flatMap, Function.comp_def,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

end Counting

end Contraction.AtOne
