import TranscendentalSyntax.Execution.QuantitativeWords
import TranscendentalSyntax.Execution.QuantitativeCycle

/-!
# Forward start and cyclic rotation

Choose a forward start only to give a finite word representative;
the original interaction is retained up to its actual isomorphism.
-/
namespace TranscendentalSyntax
namespace QuantitativeCycle

open Interaction
universe u
variable {ι : Type u}

theorem some_of_not_none (w : List (Option ι)) (m : Nat) (hm : m < w.length)
    (h : w[m]? ≠ some none) : ∃ i, w[m]? = some (some i) := by
  rw [List.getElem?_eq_getElem hm] at h ⊢
  cases e : w[m] with
  | none => exact False.elim (h (congrArg some e))
  | some i => exact ⟨i,rfl⟩

theorem forward_normalization (w : List (Option ι)) (hn : 0 < w.length)
    (ha : Alternating w) :
    ∃ (n : Nat) (f : Fin n → ι) (k : Nat),
      w.length = 2*n ∧ 0 < n ∧ k < 2*n ∧ preserves (word f) w k := by
  classical
  obtain ⟨n,hlen⟩ := alternating_even w hn ha
  have hn' : 0 < n := by omega
  let k := if w[0]? = some none then 1 else 0
  have hk : k ≤ 1 := by dsimp [k]; split <;> omega
  have hfwd : ∀ j : Fin n, ∃ i, w[2*j.val+k]? = some (some i) := by
    intro j
    have hb : 2*j.val+k < w.length := by omega
    apply some_of_not_none w _ hb
    intro he
    have hp := (parity_of_alternating w ha _ hb).mp he
    by_cases h₀ : w[0]? = some none
    · have hk' : k=1 := by simp [k,h₀]
      rw [hk'] at hp
      exact (by omega : ¬ ((2*j.val+1)%2=0)) (hp.mpr h₀)
    · have hk' : k=0 := by simp [k,h₀]
      rw [hk'] at hp
      exact h₀ (hp.mp (by omega))
  let f : Fin n → ι := fun j => Classical.choose (hfwd j)
  have hval : ∀ j : Fin n, w[2*j.val+k]? = some (some (f j)) :=
    fun j => Classical.choose_spec (hfwd j)
  refine ⟨n,f,k,hlen,hn',by omega,?_⟩
  intro m hm
  rw [word_length] at hm ⊢
  let j : Fin n := ⟨m/2,by omega⟩
  by_cases he : m%2=0
  · have em : m=2*j.val := by dsimp [j]; omega
    rw [em,Nat.mod_eq_of_lt (show 2*j.val+k<2*n by omega),word_even]
    exact hval j
  · have em : m=2*j.val+1 := by dsimp [j]; omega
    rw [em,word_odd]
    let p := (2*j.val+1+k)%(2*n)
    have hp : p < w.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
    apply (parity_of_alternating w ha p hp).mpr
    by_cases h₀ : w[0]?=some none
    · have hk' : k=1 := by simp [k,h₀]
      have he' : p%2=0 := by
        dsimp [p]
        rw [hk']
        by_cases hj : 2*j.val+2<2*n
        · rw [Nat.mod_eq_of_lt (show 2*j.val+1+1<2*n by omega)]
          omega
        · rw [show 2*j.val+1+1=2*n by omega,Nat.mod_self]
      exact iff_of_true he' h₀
    · have hk' : k=0 := by simp [k,h₀]
      have he' : p%2≠0 := by
        dsimp [p]
        rw [hk',Nat.mod_eq_of_lt (show 2*j.val+1+0<2*n by omega)]
        omega
      exact iff_of_false he' h₀

theorem doubled_mod (n j k : Nat) :
    (2*j+2*k)%(2*n) = 2*((j+k)%n) := by
  rw [← Nat.mul_add,Nat.mul_mod_mul_left]

theorem doubled_mod_odd (n j k : Nat) (hn : 0<n) :
    (2*j+1+2*k)%(2*n) = 2*((j+k)%n)+1 := by
  rw [show 2*j+1+2*k=(2*j+2*k)+1 by omega,← Nat.mod_add_mod,doubled_mod n j k]
  exact Nat.mod_eq_of_lt (by have h := Nat.mod_lt (j+k) hn; omega)

theorem word_rotation {n : Nat} (f g : Fin n → ι) (k : Fin n) :
    preserves (word f) (word g) (2*k.val) ↔
      ∀ j : Fin n, g (j+k) = f j := by
  constructor
  · intro h j
    have he := h (2*j.val) (by rw [word_length]; omega)
    rw [word_length,doubled_mod n j.val k.val,word_even] at he
    have h' : (word g)[2*(j+k).val]? = some (some (f j)) := he
    rw [word_even] at h'
    exact Option.some.inj (Option.some.inj h')
  · intro h m hm
    rw [word_length] at hm ⊢
    let j : Fin n := ⟨m/2,by omega⟩
    by_cases he : m%2=0
    · have em : m=2*j.val := by dsimp [j]; omega
      rw [em,doubled_mod n j.val k.val,word_even]
      change (word g)[2*(j+k).val]? = some (some (f j))
      rw [word_even,h j]
    · have em : m=2*j.val+1 := by dsimp [j]; omega
      rw [em,doubled_mod_odd n j.val k.val (by omega),word_odd]
      change (word g)[2*(j+k).val+1]? = some none
      exact word_odd g (j+k)

theorem word_preserves_even {n : Nat} (f g : Fin n → ι) (hn : 0<n)
    {k : Nat} (hk : k<2*n) (h : preserves (word f) (word g) k) :
    k%2=0 := by
  have he := h 0 (by rw [word_length]; omega)
  rw [word_length,Nat.zero_add,Nat.mod_eq_of_lt hk] at he
  have h₀ := word_even f (⟨0,hn⟩ : Fin n)
  change (word f)[0]? = some (some (f ⟨0,hn⟩)) at h₀
  rw [h₀] at he
  by_cases h' : k%2=0
  · exact h'
  · let j : Fin n := ⟨k/2,by omega⟩
    have eq : k=2*j.val+1 := by dsimp [j]; omega
    rw [eq,word_odd] at he
    cases he

theorem word_iso_iff {n : Nat} (f g : Fin n → ι) (hn : 0<n) :
    Isomorphic (cycle (word f)) (cycle (word g)) ↔
      ∃ k : Fin n, ∀ j : Fin n, g (j+k)=f j := by
  rw [isomorphic_iff_rotation _ _ (by simp) (by simp; omega)]
  constructor
  · rintro ⟨k,hk,h⟩
    rw [word_length] at hk
    have he := word_preserves_even f g hn hk h
    let j : Fin n := ⟨k/2,by omega⟩
    have eq : 2*j.val=k := by dsimp [j]; omega
    exact ⟨j,(word_rotation f g j).mp (eq ▸ h)⟩
  · rintro ⟨k,h⟩
    exact ⟨2*k.val,by rw [word_length]; omega,(word_rotation f g k).mpr h⟩

end QuantitativeCycle
end TranscendentalSyntax
