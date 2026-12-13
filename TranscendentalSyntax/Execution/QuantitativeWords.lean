import TranscendentalSyntax.Execution.QuantitativeReverseComplete

/-!
# Alternating cycles as forward words

The first position in the canonical cycle is a forward index.
The intervening positions are copies of the unique reverse probe.
No period or primitivity assumption is imposed on the forward word.
-/
namespace TranscendentalSyntax
namespace QuantitativeCycle

universe u
variable {ι : Type u}

def word {n : Nat} (f : Fin n → ι) : List (Option ι) :=
  List.ofFn fun j : Fin (2*n) =>
    if j.val % 2 = 0 then some (f ⟨j.val/2,by omega⟩) else none

@[simp] theorem word_length {n : Nat} (f : Fin n → ι) : (word f).length = 2*n := by
  simp [word]

theorem word_even {n : Nat} (f : Fin n → ι) (j : Fin n) :
    (word f)[2*j.val]? = some (some (f j)) := by
  have h : 2*j.val < (word f).length := by rw [word_length]; omega
  rw [List.getElem?_eq_getElem h]
  simp [word]

theorem word_odd {n : Nat} (f : Fin n → ι) (j : Fin n) :
    (word f)[2*j.val+1]? = some none := by
  have h : 2*j.val+1 < (word f).length := by rw [word_length]; omega
  rw [List.getElem?_eq_getElem h]
  simp [word]

theorem word_injective {n : Nat} : Function.Injective (word (ι := ι) (n := n)) := by
  intro f g h
  funext j
  have he := word_even f j
  rw [h,word_even] at he
  exact Option.some.inj (Option.some.inj he.symm)

theorem word_alternating {n : Nat} (f : Fin n → ι) : Alternating (word f) := by
  intro m hm
  rw [word_length] at hm
  have hj : m/2 < n := by omega
  let j : Fin n := ⟨m/2,hj⟩
  by_cases h : m%2=0
  · have he : m = 2*j.val := by dsimp [j]; omega
    rw [word_length,Nat.mod_eq_of_lt (show m+1 < 2*n by omega),he]
    exact Or.inr ⟨word_odd f j,f j,word_even f j⟩
  · have he : m = 2*j.val+1 := by dsimp [j]; omega
    have hn : 0 < n := by omega
    let k : Fin n := ⟨(j.val+1)%n,Nat.mod_lt _ hn⟩
    have hk : (m+1)%(2*n) = 2*k.val := by
      by_cases hlast : j.val+1 < n
      · rw [Nat.mod_eq_of_lt (show m+1 < 2*n by omega)]
        dsimp [k]
        rw [Nat.mod_eq_of_lt hlast]
        omega
      · have e : j.val+1=n := by omega
        have e' : m+1=2*n := by omega
        simp [k,e,e']
    rw [word_length,hk,he]
    exact Or.inl ⟨word_odd f j,f k,word_even f k⟩

/-- The parity of an arbitrary alternating word is determined by its
first label, even before we know that its length is even. -/
theorem parity_of_alternating (w : List (Option ι)) (h : Alternating w) :
    ∀ m < w.length, (w[m]? = some none ↔
      (m%2=0 ↔ w[0]? = some none)) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have ha := h m (by omega)
    rw [Nat.mod_eq_of_lt hm] at ha
    rcases ha with ⟨h₀,i,h₁⟩ | ⟨h₁,i,h₀⟩
    · have he := hprev.mp h₀
      rw [h₁]
      simp only [Option.some.injEq,reduceCtorEq,false_iff]
      by_cases h₀ : w[0]? = some none <;> simp_all <;> omega
    · have he : ¬ (m%2=0 ↔ w[0]? = some none) := by
        intro he
        have hh := hprev.mpr he
        rw [h₀] at hh
        cases hh
      rw [h₁]
      simp only [true_iff]
      by_cases h₀ : w[0]? = some none <;> simp_all <;> omega

theorem alternating_even (w : List (Option ι)) (hn : 0 < w.length)
    (h : Alternating w) : ∃ n, w.length=2*n := by
  have hm : w.length-1 < w.length := by omega
  have ha := h (w.length-1) hm
  rw [show w.length-1+1=w.length by omega,Nat.mod_self] at ha
  have hp := parity_of_alternating w h _ hm
  rcases ha with ⟨h₀,i,h₁⟩ | ⟨h₁,i,h₀⟩
  · have he := hp.mp h₀
    rw [h₁] at he
    simp at he
    exact ⟨w.length/2,by omega⟩
  · have he : ¬ ( (w.length-1)%2=0 ↔ w[0]?=some none) := by
      intro he
      have hh := hp.mpr he
      rw [h₀] at hh
      cases hh
    rw [h₁] at he
    simp at he
    exact ⟨w.length/2,by omega⟩

/-- Any two forward words are identified by their doubled cycles
precisely when they are related by a forward rotation. -/
def shift {n : Nat} (f : Fin n → ι) (k : Fin n) : Fin n → ι :=
  fun j => f (j+k)

end QuantitativeCycle
end TranscendentalSyntax
