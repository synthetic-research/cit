import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Operator

/-!
# Order two without square zero

The Remark "Order two without square zero", being placed in Paper II Section 3, its first part,
for the list model without labels: the contraction operator `D_B` of Paper II (Algebra) at main
1bc4e5e9, Definition 3.3 (ALG-015), does not square to zero. The two matchings on `b` with two
pairs of `[b⁺(t), b⁻(t), b⁺(t), b⁻(t)]` cover every position, so by the matching identity,
Proposition 3.9 (ALG-021), in Lean `contraction_pow_ofFamily`,
`D_b² [b⁺(t), b⁻(t), b⁺(t), b⁻(t)] = 2! · 2 [ ] = 4 [ ]`.

* `contraction_sq_alternating`: `D_b² [b⁺(t), b⁻(t), b⁺(t), b⁻(t)] = 4 [ ]`, for every symbol `b`
  and every term `t`. The remark writes the literals without arguments; here they share the
  argument `t`.
* `contraction_sq_ne_zero`: so `D_b² ≠ 0` when `2 ≠ 0` in the field, as in characteristic `0`,
  where Paper II works. By Proposition 3.7 (ALG-019), `D_B` is a differential operator of order at
  most two; one that does not square to zero is not the operator of a Batalin–Vilkovisky algebra.
* `contraction_sq_eq_zero_of_two_eq_zero`: in characteristic `2`, on the contrary, `D_A² = 0` for
  every set of symbols `A`, as `D_A² = 2 ∑ C/M` over the solvable matchings with two pairs.
* `matchings_alternatingFamily`: the solvable matchings on `b` with two pairs are `{(0, 1), (2, 3)}`
  and `{(0, 3), (2, 1)}`; `residual_eq_one_of_forall_mem_support`: the contraction along pairs that
  cover every position is `[ ]`.

The rest of the remark, on the stationary points of the contraction flow and the master equation,
uses the fusion bracket (Definition 3.5, ALG-017). The bracket is formalised for any linear
operator as `fusionBracket` (`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`),
where `OrderAtMostTwo.stationary_iff` gives the stationary points, `D F + ½ {F, F} = 0` exactly when
`D(e^F) = 0`, for an operator of order at most two; `classContraction_stationary_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`) states them for `D_B`
in a linear contraction system with (C2) and (C3), and the operator `D_B` of the list model is of
order at most two by `orderAtMostTwo_contraction_of_listSystem`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/OrderTwo.lean`).

The package declarations used are `contraction`, `contraction_pow_ofFamily`, `End_ext_ofFamily`,
`matchingSum`, `solvableMatchings` and `mem_solvableMatchings`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Operator.lean`); `Item.head`, `Item.arg`,
`IsPair`, `IsMatching`, `Solvable`, `solves_equations_iff`, `support` and `residual`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`); `Configuration`, `mk`,
`ofFamily` and `ofFamily_fin`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`); and
`ConfigurationAlgebra` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Algebra.lean`).
The core declarations used are `Item`, `Term`, `Term.var` and `Sign`.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification Configuration MonoidAlgebra

universe u

variable {Symbol : Type u}

/-- The contraction along a set of pairs that covers every position is `[ ]`. -/
theorem residual_eq_one_of_forall_mem_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → Item Symbol} {M : Finset (ι × ι)} (h : ∀ i, i ∈ support M) : residual e M = 1 := by
  have : IsEmpty {i // i ∉ support M} := ⟨fun i => i.2 (h i)⟩
  rw [residual, ofFamily, Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero]
  rfl

section Example

variable (b : Symbol) (t : Term Symbol)

/-- The family `b⁺(t), b⁻(t), b⁺(t), b⁻(t)`: `b⁺(t)` at the even indices, `b⁻(t)` at the odd
ones. -/
def alternatingFamily (i : Fin 4) : Item Symbol :=
  .literal ⟨if i.val % 2 = 0 then .pos else .neg, b, t⟩

theorem head_alternatingFamily (i : Fin 4) :
    Item.head (alternatingFamily b t i) = some (if i.val % 2 = 0 then .pos else .neg, b) := rfl

theorem arg_alternatingFamily (i : Fin 4) : Item.arg (alternatingFamily b t i) = t := rfl

theorem isPair_alternatingFamily_iff {P : Fin 4 × Fin 4} :
    IsPair {b} (alternatingFamily b t) P ↔ P.1.val % 2 = 0 ∧ P.2.val % 2 = 1 := by
  simp only [IsPair, Set.mem_singleton_iff, exists_eq_left, head_alternatingFamily,
    Option.some.injEq, Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
    · rw [ite_eq_right h] at h1
      exact absurd h1 (by decide)
    · rw [ite_eq_left (by omega)] at h2
      exact absurd h2 (by decide)
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1, ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩

theorem solvable_alternatingFamily (M : Finset (Fin 4 × Fin 4)) :
    Solvable (alternatingFamily b t) M :=
  ⟨Term.var, solves_equations_iff.2 fun P _ => by
    rw [arg_alternatingFamily, arg_alternatingFamily]⟩

/-- The matching `{(0, 1), (2, 3)}` of the family. -/
def alternatingMatchingOne : Finset (Fin 4 × Fin 4) := {(0, 1), (2, 3)}

/-- The matching `{(0, 3), (2, 1)}` of the family. -/
def alternatingMatchingTwo : Finset (Fin 4 × Fin 4) := {(0, 3), (2, 1)}

theorem isPair_alternatingFamily_cases {P : Fin 4 × Fin 4}
    (h : IsPair {b} (alternatingFamily b t) P) : (P.1 = 0 ∨ P.1 = 2) ∧ (P.2 = 1 ∨ P.2 = 3) := by
  obtain ⟨h1, h2⟩ := (isPair_alternatingFamily_iff b t).1 h
  have := P.1.isLt
  have := P.2.isLt
  refine ⟨?_, ?_⟩
  · rcases (by omega : P.1.val = 0 ∨ P.1.val = 2) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · rcases (by omega : P.2.val = 1 ∨ P.2.val = 3) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)

/-- The matchings on `b` with two pairs are `{(0, 1), (2, 3)}` and `{(0, 3), (2, 1)}`. -/
theorem eq_of_isMatching_alternatingFamily {M : Finset (Fin 4 × Fin 4)}
    (hM : IsMatching {b} (alternatingFamily b t) M) (hcard : M.card = 2) :
    M = alternatingMatchingOne ∨ M = alternatingMatchingTwo := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
  have hx := isPair_alternatingFamily_cases b t (hM.isPair x (by simp))
  have hy := isPair_alternatingFamily_cases b t (hM.isPair y (by simp))
  have h1 : x.1 ≠ y.1 := fun h => hxy (hM.fst_inj x (by simp) y (by simp) h)
  have h2 : x.2 ≠ y.2 := fun h => hxy (hM.snd_inj x (by simp) y (by simp) h)
  obtain ⟨a, c⟩ := x
  obtain ⟨d, f⟩ := y
  simp only at hx hy h1 h2
  rcases hx with ⟨rfl | rfl, rfl | rfl⟩ <;> rcases hy with ⟨rfl | rfl, rfl | rfl⟩ <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | decide

theorem isMatching_alternatingFamily_of {M : Finset (Fin 4 × Fin 4)}
    (hM : ∀ P ∈ M, P.1.val % 2 = 0 ∧ P.2.val % 2 = 1)
    (h1 : ∀ P ∈ M, ∀ Q ∈ M, P.1 = Q.1 → P = Q) (h2 : ∀ P ∈ M, ∀ Q ∈ M, P.2 = Q.2 → P = Q) :
    IsMatching {b} (alternatingFamily b t) M :=
  ⟨fun P hP => (isPair_alternatingFamily_iff b t).2 (hM P hP), h1, h2⟩

/-- The solvable matchings on `b` with two pairs. -/
theorem matchings_alternatingFamily :
    (solvableMatchings {b} (alternatingFamily b t)).filter (·.card = 2) =
      {alternatingMatchingOne, alternatingMatchingTwo} := by
  ext M
  simp only [Finset.mem_filter, mem_solvableMatchings, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hM, -⟩, hcard⟩
    exact eq_of_isMatching_alternatingFamily b t hM hcard
  · rintro (rfl | rfl)
    · exact ⟨⟨isMatching_alternatingFamily_of b t (by decide) (by decide) (by decide),
        solvable_alternatingFamily b t _⟩, by decide⟩
    · exact ⟨⟨isMatching_alternatingFamily_of b t (by decide) (by decide) (by decide),
        solvable_alternatingFamily b t _⟩, by decide⟩

/-- The configuration of the family is `[b⁺(t), b⁻(t), b⁺(t), b⁻(t)]`. -/
theorem ofFamily_alternatingFamily :
    ofFamily (alternatingFamily b t) =
      mk [.literal ⟨.pos, b, t⟩, .literal ⟨.neg, b, t⟩, .literal ⟨.pos, b, t⟩,
        .literal ⟨.neg, b, t⟩] := by
  rw [← ofFamily_fin]
  rfl

variable (k : Type*) [Field k]

/-- The square of `D_b` on the family `b⁺(t), b⁻(t), b⁺(t), b⁻(t)`: by the matching identity,
Paper II (Algebra) at main 1bc4e5e9, Proposition 3.9 (ALG-021), it is `2!` times the sum of the
contractions along the two matchings with two pairs, each `[ ]`. -/
theorem contraction_sq_alternatingFamily :
    (contraction k {b} ^ 2) (single (ofFamily (alternatingFamily b t)) 1) = single 1 4 := by
  rw [contraction_pow_ofFamily, matchingSum, matchings_alternatingFamily,
    Finset.sum_pair (by decide), residual_eq_one_of_forall_mem_support (by decide),
    residual_eq_one_of_forall_mem_support (by decide),
    ← MonoidAlgebra.single_add, MonoidAlgebra.smul_single', Nat.factorial_two]
  norm_num

/-- **Order two without square zero**, the Remark being placed in Paper II Section 3: on lists,
`D_b² [b⁺(t), b⁻(t), b⁺(t), b⁻(t)] = 4 [ ]`, with `D_b` the contraction operator of Paper II
(Algebra) at main 1bc4e5e9, Definition 3.3 (ALG-015). -/
theorem contraction_sq_alternating :
    (contraction k {b} ^ 2)
        (single (mk [.literal ⟨.pos, b, t⟩, .literal ⟨.neg, b, t⟩, .literal ⟨.pos, b, t⟩,
          .literal ⟨.neg, b, t⟩]) 1) = single 1 4 := by
  rw [← ofFamily_alternatingFamily, contraction_sq_alternatingFamily]

end Example

variable (k : Type*) [Field k]

/-- **Order two without square zero**, the Remark being placed in Paper II Section 3: on lists, the
square of the contraction operator `D_b` of Paper II (Algebra) at main 1bc4e5e9, Definition 3.3
(ALG-015), is not zero when `2 ≠ 0` in the field. -/
theorem contraction_sq_ne_zero (b : Symbol) (h : (2 : k) ≠ 0) : contraction k {b} ^ 2 ≠ 0 := by
  intro h0
  have := contraction_sq_alternatingFamily b (Term.var 0) k
  rw [h0, LinearMap.zero_apply, eq_comm, MonoidAlgebra.single_eq_zero] at this
  exact (mul_ne_zero h h) (by norm_num at this ⊢; exact this)

/-- In characteristic `2` the contraction operator squares to zero, as `D_A² = 2 ∑ C/M` over the
matchings with two pairs. -/
theorem contraction_sq_eq_zero_of_two_eq_zero (A : Set Symbol) (h : (2 : k) = 0) :
    contraction k A ^ 2 = 0 :=
  End_ext_ofFamily k fun n e => by
    rw [contraction_pow_ofFamily, Nat.factorial_two, Nat.cast_ofNat, h, zero_smul,
      LinearMap.zero_apply]

end Contraction
