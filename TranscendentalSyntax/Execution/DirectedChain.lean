import TranscendentalSyntax.Execution.Trees

/-!
# Finite directed chains with unique predecessors and successors

A maximal simple directed chain in a finite connected partial
injection exhausts the vertices. The only extra edge allowed is
from its last vertex to its first (including a one-vertex loop).
-/

namespace TranscendentalSyntax
namespace DirectedChain

def Simple (R : Nat → Nat → Prop) (N d : Nat) (x : Nat → Nat) : Prop :=
  (∀ i ≤ d, x i < N) ∧
  (∀ i ≤ d, ∀ j ≤ d, x i = x j → i = j) ∧
  (∀ i < d, R (x i) (x (i+1)))

def Inside (d : Nat) (x : Nat → Nat) (v : Nat) : Prop :=
  ∃ i ≤ d, x i = v

theorem length_le {R : Nat → Nat → Prop} {N d : Nat} {x : Nat → Nat}
    (h : Simple R N d x) : d+1 ≤ N :=
  le_of_injective_below x (fun i hi => h.1 i (by omega))
    (fun i hi j hj he => h.2.1 i (by omega) j (by omega) he)

private theorem max_exists (Q : Nat → Prop) (N : Nat)
    (h : ∃ d ≤ N, Q d) : ∃ d ≤ N, Q d ∧ ∀ e ≤ N, Q e → e ≤ d := by
  induction N with
  | zero =>
    obtain ⟨d,hd,hq⟩ := h
    have he : d = 0 := by omega
    subst d
    exact ⟨0,Nat.le_refl _,hq,fun e he _ => he⟩
  | succ N ih =>
    by_cases hq : Q (N+1)
    · exact ⟨N+1,Nat.le_refl _,hq,fun e he _ => he⟩
    · obtain ⟨d,hd,hdq⟩ := h
      have hd' : d ≤ N := by
        by_cases he : d = N+1
        · rw [he] at hdq
          exact False.elim (hq hdq)
        · omega
      obtain ⟨k,hk,hkq,hm⟩ := ih ⟨d,hd',hdq⟩
      refine ⟨k,by omega,hkq,?_⟩
      intro e he hE
      by_cases he' : e = N+1
      · rw [he'] at hE
        exact False.elim (hq hE)
      · exact hm e (by omega) hE

private theorem extend_right {R : Nat → Nat → Prop} {N d : Nat}
    {x : Nat → Nat} (h : Simple R N d x) {v : Nat} (hv : v < N)
    (he : R (x d) v) (hn : ¬ Inside d x v) :
    ∃ y, Simple R N (d+1) y := by
  let y := fun i => if i ≤ d then x i else v
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h' : i ≤ d
    · simpa [y,h'] using h.1 i h'
    · simp [y,h',hv]
  · intro i hi j hj hij
    by_cases hI : i ≤ d <;> by_cases hJ : j ≤ d
    · exact h.2.1 i hI j hJ (by simpa [y,hI,hJ] using hij)
    · exact False.elim (hn ⟨i,hI,by simpa [y,hI,hJ] using hij⟩)
    · exact False.elim (hn ⟨j,hJ,by simpa [y,hI,hJ] using hij.symm⟩)
    · omega
  · intro i hi
    by_cases h' : i < d
    · simpa [y,show i ≤ d by omega,show i+1 ≤ d by omega] using h.2.2 i h'
    · have h'' : i = d := by omega
      subst i
      simpa [y,show ¬ d+1 ≤ d by omega] using he

private theorem extend_left {R : Nat → Nat → Prop} {N d : Nat}
    {x : Nat → Nat} (h : Simple R N d x) {v : Nat} (hv : v < N)
    (he : R v (x 0)) (hn : ¬ Inside d x v) :
    ∃ y, Simple R N (d+1) y := by
  let y := fun i => match i with | 0 => v | j+1 => x j
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact hv
    | succ i => exact h.1 i (by omega)
  · intro i hi j hj hij
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact False.elim (hn ⟨j,by omega,hij.symm⟩)
    | succ i =>
      cases j with
      | zero => exact False.elim (hn ⟨i,by omega,hij⟩)
      | succ j =>
        have h' := h.2.1 i (by omega) j (by omega) hij
        omega
  · intro i hi
    cases i with
    | zero => exact he
    | succ i => exact h.2.2 i (by omega)

/-- A maximal simple chain. In addition to its internal edges, the
only possible edge incident with it is the closing edge. -/
theorem maximal_chain (R : Nat → Nat → Prop) (N : Nat) (hN : 0 < N)
    (hbound : ∀ a b, R a b → a < N ∧ b < N)
    (hout : ∀ a b c, R a b → R a c → b = c)
    (hin : ∀ a b c, R a c → R b c → a = b) :
    ∃ d x, Simple R N d x ∧
      (∀ a b, R a b → Inside d x a → Inside d x b) ∧
      (∀ a b, R a b → Inside d x b → Inside d x a) ∧
      (∀ i ≤ d, ∀ j ≤ d, R (x i) (x j) →
        (i < d ∧ j = i+1) ∨ (i = d ∧ j = 0)) := by
  let Q := fun d => ∃ x, Simple R N d x
  have hQ : ∃ d ≤ N, Q d := by
    refine ⟨0,Nat.zero_le _,fun _ => 0,?_⟩
    exact ⟨fun _ _ => hN,fun i hi j hj _ => by omega,fun i hi => by omega⟩
  obtain ⟨d,hd,⟨x,hx⟩,hm⟩ := max_exists Q N hQ
  have hb := length_le hx
  refine ⟨d,x,hx,?_,?_,?_⟩
  · intro a b he ⟨i,hi,ha⟩
    subst a
    by_cases h' : i < d
    · exact ⟨i+1,by omega,hout _ _ _ (hx.2.2 i h') he⟩
    · have hi' : i = d := by omega
      subst i
      by_cases hinside : Inside d x b
      · exact hinside
      · obtain ⟨y,hy⟩ := extend_right hx (hbound _ _ he).2 he hinside
        have := hm (d+1) hb ⟨y,hy⟩
        omega
  · intro a b he ⟨i,hi,hb'⟩
    subst b
    by_cases h' : i = 0
    · subst i
      by_cases hinside : Inside d x a
      · exact hinside
      · obtain ⟨y,hy⟩ := extend_left hx (hbound _ _ he).1 he hinside
        have := hm (d+1) hb ⟨y,hy⟩
        omega
    · have hprev : R (x (i-1)) (x i) := by
        have hh := hx.2.2 (i-1) (by omega)
        rwa [show i-1+1 = i by omega] at hh
      exact ⟨i-1,by omega,hin _ _ _ hprev he⟩
  · intro i hi j hj he
    by_cases h' : i < d
    · exact Or.inl ⟨h', (hx.2.1 j hj (i+1) (by omega) (hout _ _ _ he (hx.2.2 i h')))⟩
    · right
      have hi' : i = d := by omega
      refine ⟨hi',?_⟩
      by_cases hj' : j = 0
      · exact hj'
      · have hprev : R (x (j-1)) (x j) := by
          have hh := hx.2.2 (j-1) (by omega)
          rwa [show j-1+1 = j by omega] at hh
        have heq := hx.2.1 i hi (j-1) (by omega) (hin _ _ _ he hprev)
        omega

end DirectedChain
end TranscendentalSyntax
