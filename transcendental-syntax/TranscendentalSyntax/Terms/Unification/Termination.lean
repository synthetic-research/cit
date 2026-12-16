import TranscendentalSyntax.Terms.Unification.Weight

/-!
# Study 21 — A well-founded lexicographic progress relation

The three progress coordinates have different purposes:
1. fewer distinct active variables after safe elimination, even when
   substitution duplicates large terms;
2. lower total term weight after reflexive deletion or pair decomposition;
3. a lower orientation flag after swapping a non-variable left side with
   a variable right side.

The lexicographic combination is well-founded. Each reduction performed
by the executable finite unifier decreases it, subject to a common
finite variable-index bound.
-/

namespace TranscendentalSyntax
namespace UnificationTermination

universe u
variable {Symbol : Type u}

open FiniteUnification UnificationProgress UnificationObstructions

/-- The strict lexicographic order on the three natural coordinates. -/
abbrev RankLess (a b : Nat × Nat × Nat) : Prop :=
  Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) a b

/-- Rank decrease on actual finite equation states. -/
abbrev StateLess (N : Nat)
    (a b : List (Equation Symbol)) : Prop :=
  RankLess (progress N a) (progress N b)

/-- No infinite chain of strict lexicographic decreases is possible. -/
theorem state_wellFounded (N : Nat) :
    WellFounded (StateLess (Symbol := Symbol) N) := by
  exact InvImage.wf (progress (Symbol := Symbol) N)
    (Prod.lex Nat.lt_wfRel
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

theorem eliminate_smaller (N x : Nat)
    (rhs : Term Symbol) (rest : List (Equation Symbol))
    (h : Term.Absent x rhs) (hx : x < N) :
    StateLess N (transform (Term.single x rhs) rest)
      ((Term.var x,rhs)::rest) := by
  apply Prod.Lex.left
  exact elimination_reduces_variables N x rhs rest h hx

theorem reflexive_smaller (N : Nat)
    (t : Term Symbol) (rest : List (Equation Symbol)) :
    StateLess N rest ((t,t)::rest) := by
  have hle : activeCount N rest ≤
      activeCount N ((t,t)::rest) :=
    activeCount_reflexive_le N t rest
  by_cases hlt : activeCount N rest <
      activeCount N ((t,t)::rest)
  · exact Prod.Lex.left _ _ hlt
  · have heq : activeCount N rest =
        activeCount N ((t,t)::rest) := by omega
    change RankLess
      (activeCount N rest,totalWeight rest,orientationFlag rest)
      (activeCount N ((t,t)::rest),
       totalWeight ((t,t)::rest),orientationFlag ((t,t)::rest))
    rw [heq]
    exact Prod.Lex.right _
      (Prod.Lex.left _ _ (weight_reflexive_lt t rest))

theorem pair_smaller (N : Nat)
    (a b c d : Term Symbol) (rest : List (Equation Symbol)) :
    StateLess N ((a,c)::(b,d)::rest)
      ((Term.pair a b,Term.pair c d)::rest) := by
  have hle := activeCount_pair_le N a b c d rest
  by_cases hlt : activeCount N ((a,c)::(b,d)::rest) <
      activeCount N ((Term.pair a b,Term.pair c d)::rest)
  · exact Prod.Lex.left _ _ hlt
  · have heq : activeCount N ((a,c)::(b,d)::rest) =
        activeCount N ((Term.pair a b,Term.pair c d)::rest) := by omega
    change RankLess
      (activeCount N ((a,c)::(b,d)::rest),
       totalWeight ((a,c)::(b,d)::rest),
       orientationFlag ((a,c)::(b,d)::rest))
      (activeCount N ((Term.pair a b,Term.pair c d)::rest),
       totalWeight ((Term.pair a b,Term.pair c d)::rest),
       orientationFlag ((Term.pair a b,Term.pair c d)::rest))
    rw [heq]
    exact Prod.Lex.right _
      (Prod.Lex.left _ _ (weight_pair_lt a b c d rest))

theorem orient_symbol_smaller (N x : Nat)
    (a : Symbol) (rest : List (Equation Symbol)) :
    StateLess N ((Term.var x,Term.symbol a)::rest)
      ((Term.symbol a,Term.var x)::rest) := by
  have hcount := activeCount_flip_eq N x (Term.symbol a) rest
  have hweight := weight_flip_eq (Term.symbol a) x rest
  change RankLess
    (activeCount N ((.var x,.symbol a)::rest),
      totalWeight ((.var x,.symbol a)::rest),
      orientationFlag ((.var x,.symbol a)::rest))
    (activeCount N ((.symbol a,.var x)::rest),
      totalWeight ((.symbol a,.var x)::rest),
      orientationFlag ((.symbol a,.var x)::rest))
  rw [←hcount, ←hweight]
  exact Prod.Lex.right _
    (Prod.Lex.right _ (orientation_symbol_lt a x rest))

theorem orient_pair_smaller (N x : Nat)
    (a b : Term Symbol) (rest : List (Equation Symbol)) :
    StateLess N ((Term.var x,Term.pair a b)::rest)
      ((Term.pair a b,Term.var x)::rest) := by
  have hcount := activeCount_flip_eq N x (Term.pair a b) rest
  have hweight := weight_flip_eq (Term.pair a b) x rest
  change RankLess
    (activeCount N ((.var x,.pair a b)::rest),
      totalWeight ((.var x,.pair a b)::rest),
      orientationFlag ((.var x,.pair a b)::rest))
    (activeCount N ((.pair a b,.var x)::rest),
      totalWeight ((.pair a b,.var x)::rest),
      orientationFlag ((.pair a b,.var x)::rest))
  rw [←hcount, ←hweight]
  exact Prod.Lex.right _
    (Prod.Lex.right _ (orientation_pair_lt a b x rest))

end UnificationTermination
end TranscendentalSyntax
