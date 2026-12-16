import TranscendentalSyntax.Terms.Unification.Progress

/-!
# Study 21 — The remaining components of a termination measure

The primary component counts distinct live variables. When that count
does not decrease, deletion and constructor decomposition strictly
decrease total term weight. Equation orientation may leave both those
components unchanged; an additional one-bit head orientation marker
then strictly decreases.

We prove these facts on the actual equation lists used by the executable
solver. In particular, we do not posit termination as an axiom.
-/

namespace TranscendentalSyntax
namespace UnificationProgress

universe u
variable {Symbol : Type u}

open FiniteUnification UnificationObstructions

/-- Total weight of both sides of every finite equation. -/
def totalWeight : List (Equation Symbol) → Nat
  | [] => 0
  | (a,b)::rest => weight a + weight b + totalWeight rest

/-- Reflexive deletion strictly decreases total weight. -/
theorem weight_reflexive_lt (t : Term Symbol)
    (rest : List (Equation Symbol)) :
    totalWeight rest < totalWeight ((t,t)::rest) := by
  simp only [totalWeight]
  have hpositive : 0 < weight t := by
    cases t <;> simp [weight]
  omega

/-- Constructor decomposition strictly decreases total weight by
    precisely two pair nodes; no term is duplicated in this step. -/
theorem weight_pair_lt (a b c d : Term Symbol)
    (rest : List (Equation Symbol)) :
    totalWeight ((a,c)::(b,d)::rest) <
      totalWeight ((Term.pair a b,Term.pair c d)::rest) := by
  simp only [totalWeight,weight]
  omega

/-- An oriented equation and its reversal have exactly the same
    total weight. -/
theorem weight_flip_eq (t : Term Symbol) (x : Nat)
    (rest : List (Equation Symbol)) :
    totalWeight ((t,Term.var x)::rest) =
      totalWeight ((Term.var x,t)::rest) := by
  simp [totalWeight,Nat.add_comm,Nat.add_assoc]

/-- The final component is one precisely when the head equation has
    a non-variable left side and a variable right side. -/
def orientationFlag : List (Equation Symbol) → Nat
  | (Term.symbol _,Term.var _)::_ => 1
  | (Term.pair _ _,Term.var _)::_ => 1
  | _ => 0

theorem orientation_symbol_lt (a : Symbol) (x : Nat)
    (rest : List (Equation Symbol)) :
    orientationFlag ((Term.var x,Term.symbol a)::rest) <
      orientationFlag ((Term.symbol a,Term.var x)::rest) := by
  simp [orientationFlag]

theorem orientation_pair_lt (a b : Term Symbol) (x : Nat)
    (rest : List (Equation Symbol)) :
    orientationFlag ((Term.var x,Term.pair a b)::rest) <
      orientationFlag ((Term.pair a b,Term.var x)::rest) := by
  simp [orientationFlag]

/-- Every variable in the tail occurs in the list with an extra head. -/
theorem seen_tail_subset (e : Equation Symbol)
    (rest : List (Equation Symbol)) (y : Nat)
    (hy : Seen y rest) : Seen y (e::rest) := by
  obtain ⟨q,hq,ho⟩ := hy
  exact ⟨q,by simp [hq],ho⟩

/-- Left-right swapping leaves the set of live variables unchanged. -/
theorem seen_flip_iff (t : Term Symbol) (x y : Nat)
    (rest : List (Equation Symbol)) :
    Seen y ((t,Term.var x)::rest) ↔
      Seen y ((Term.var x,t)::rest) := by
  constructor
  · rintro ⟨e,he,ho⟩
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact ⟨(.var x,t),by simp, ho.symm⟩
    · exact ⟨e,by simp [he],ho⟩
  · rintro ⟨e,he,ho⟩
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact ⟨(t,.var x),by simp, ho.symm⟩
    · exact ⟨e,by simp [he],ho⟩

theorem activeCount_flip_eq (N x : Nat) (t : Term Symbol)
    (rest : List (Equation Symbol)) :
    activeCount N ((t,Term.var x)::rest) =
      activeCount N ((Term.var x,t)::rest) := by
  apply Nat.le_antisymm
  · exact activeCount_mono N _ _
      (fun y h => (seen_flip_iff t x y rest).mp h)
  · exact activeCount_mono N _ _
      (fun y h => (seen_flip_iff t x y rest).mpr h)

/-- Every variable in either pair component was already present in
    the corresponding original pair equation. -/
theorem seen_pair_subset (a b c d : Term Symbol)
    (rest : List (Equation Symbol)) (y : Nat)
    (hy : Seen y ((a,c)::(b,d)::rest)) :
    Seen y ((Term.pair a b,Term.pair c d)::rest) := by
  obtain ⟨e,he,ho⟩ := hy
  rcases List.mem_cons.mp he with hab | ht
  · subst e
    refine ⟨(Term.pair a b,Term.pair c d),by simp,?_⟩
    rcases ho with ha | hc
    · exact Or.inl (Or.inl ha)
    · exact Or.inr (Or.inl hc)
  · rcases List.mem_cons.mp ht with hcd | hr
    · subst e
      refine ⟨(Term.pair a b,Term.pair c d),by simp,?_⟩
      rcases ho with hb | hd
      · exact Or.inl (Or.inr hb)
      · exact Or.inr (Or.inr hd)
    · exact ⟨e,by simp [hr],ho⟩

theorem activeCount_pair_le (N : Nat)
    (a b c d : Term Symbol) (rest : List (Equation Symbol)) :
    activeCount N ((a,c)::(b,d)::rest) ≤
      activeCount N ((Term.pair a b,Term.pair c d)::rest) :=
  activeCount_mono N _ _
    (seen_pair_subset a b c d rest)

theorem activeCount_reflexive_le (N : Nat)
    (t : Term Symbol) (rest : List (Equation Symbol)) :
    activeCount N rest ≤ activeCount N ((t,t)::rest) :=
  activeCount_mono N _ _
    (seen_tail_subset (t,t) rest)

/-- All variables in the system have identifiers less than N. -/
def Within (N : Nat) (eqs : List (Equation Symbol)) : Prop :=
  ∀ x, Seen x eqs → x < N

theorem within_of_subset (N : Nat)
    (a b : List (Equation Symbol))
    (hsub : ∀ y, Seen y a → Seen y b)
    (h : Within N b) : Within N a :=
  fun x hx => h x (hsub x hx)

/-- The variable-identifier bound persists across elimination. -/
theorem within_eliminate (N x : Nat)
    (rhs : Term Symbol) (rest : List (Equation Symbol))
    (h : Within N ((Term.var x,rhs)::rest)) :
    Within N (transform (Term.single x rhs) rest) :=
  within_of_subset N _ _
    (fun y hy => seen_transform_subset x y rhs rest hy) h

theorem within_tail (N : Nat) (t : Term Symbol)
    (rest : List (Equation Symbol))
    (h : Within N ((t,t)::rest)) :
    Within N rest :=
  within_of_subset N _ _ (seen_tail_subset (t,t) rest) h

theorem within_pair (N : Nat) (a b c d : Term Symbol)
    (rest : List (Equation Symbol))
    (h : Within N ((Term.pair a b,Term.pair c d)::rest)) :
    Within N ((a,c)::(b,d)::rest) :=
  within_of_subset N _ _ (seen_pair_subset a b c d rest) h

theorem within_flip (N x : Nat) (t : Term Symbol)
    (rest : List (Equation Symbol))
    (h : Within N ((t,Term.var x)::rest)) :
    Within N ((Term.var x,t)::rest) :=
  within_of_subset N _ _
    (fun y hy => (seen_flip_iff t x y rest).mpr hy) h

/-- Every finite term has a finite bound on the free variable indices. -/
theorem exists_term_bound (t : Term Symbol) :
    ∃ N : Nat, ∀ x, Occurs x t → x < N := by
  induction t with
  | var y =>
      refine ⟨y+1,?_⟩
      intro x hx
      change y = x at hx
      omega
  | symbol a =>
      refine ⟨0,?_⟩
      intro x hx
      cases hx
  | pair a b ha hb =>
      obtain ⟨na,ha⟩ := ha
      obtain ⟨nb,hb⟩ := hb
      refine ⟨max na nb,?_⟩
      intro x hx
      change Occurs x a ∨ Occurs x b at hx
      rcases hx with hx | hx
      · exact Nat.lt_of_lt_of_le (ha x hx) (Nat.le_max_left ..)
      · exact Nat.lt_of_lt_of_le (hb x hx) (Nat.le_max_right ..)

/-- A finite equation list has a finite global variable-identifier bound.
    No bound is imposed on the number of occurrences of any variable. -/
theorem exists_within (eqs : List (Equation Symbol)) :
    ∃ N : Nat, Within N eqs := by
  induction eqs with
  | nil =>
      refine ⟨0,?_⟩
      intro x hx
      obtain ⟨e,he,_⟩ := hx
      cases he
  | cons e rest ih =>
      obtain ⟨na,ha⟩ := exists_term_bound e.1
      obtain ⟨nb,hb⟩ := exists_term_bound e.2
      obtain ⟨nr,hr⟩ := ih
      refine ⟨max na (max nb nr),?_⟩
      intro x hx
      obtain ⟨q,hq,ho⟩ := hx
      rcases List.mem_cons.mp hq with hfirst | hrest
      · subst q
        rcases ho with ho | ho
        · exact Nat.lt_of_lt_of_le (ha x ho)
            (Nat.le_max_left ..)
        · exact Nat.lt_of_lt_of_le (hb x ho)
            (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
      · exact Nat.lt_of_lt_of_le (hr x ⟨q,hrest,ho⟩)
          (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

/-- Lexicographic progress data for a state. The first component
    decreases on elimination, the second on deletion/decomposition,
    and the final marker on variable-side orientation. -/
noncomputable def progress (N : Nat) (eqs : List (Equation Symbol)) :
    Nat × Nat × Nat :=
  (activeCount N eqs, totalWeight eqs, orientationFlag eqs)

end UnificationProgress
end TranscendentalSyntax
