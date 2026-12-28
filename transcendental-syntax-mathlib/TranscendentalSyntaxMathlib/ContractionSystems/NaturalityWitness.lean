import TranscendentalSyntaxMathlib.ContractionSystems.ClassAlgebra
import TranscendentalSyntaxMathlib.ContractionSystems.Witnesses

/-!
# Without (C2), the contraction operator is not defined on classes

Paper II (Algebra) at main c21fa109, Definition 3.7 (ALG-015), defines `D_B [C] := ∑_P [C/P]` on
the configuration algebra `Λ(𝕂)` and shows it well defined by (C2), the standing assumption of
Section 3. The paragraph after Theorem 4.18 (ALG-038) asserts its part (2), and Corollary 4.19
(ALG-039), in every linear contraction system that satisfies (C2) and (C3), with its contraction
operator in place of `D_B`; at main 1bc4e5e9 it asked (C3) alone. That operator needs (C2):

* `avoidingSystem_not_exists_classContraction`: in the system on typed sets in which only the sets
  of pairs that avoid a position `p₀` contract (`avoidingSystem`), which satisfies (C1), (C3),
  (C4), (U) and (R) but not (C2) (`avoidingSystem_axioms`), `[a⁺, a⁻]` on the positions `p, q` and
  its transport to `p₀, q` lie in one class, but `D_B` sends the first to the class of the empty
  typed set and the second to `0`. So no operator on `Λ(𝕂)` sends every class `[C]` to
  `∑_P [C/P]`.
* `pairs_plusMinus` and `contraction_plusMinus`: `[a⁺, a⁻]` has one pair, along which `D_B`
  contracts it, in every weighted system on typed sets.

The package declarations used are `LinearContractionSystem` and `pairSupport`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `pairs`, `mem_pairs`,
`edge`, `edgeSymbol_edge`, `EdgeOn`, `weighted_single`, `selected` and `contraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `TypedSet` with
`TypedSet.single`, `TypedSet.union`, `TypedSet.erase` and `TypedSet.typ_smul`, `WitnessType` with
`WitnessType.sym`, `plusMinus`, `isMatchingOf_plusMinus`, `pairSupport_singleton`,
`typedSetSystem`, `typedSetSystem_positions`, `typedSetSystem_typ` and `typedSetSystem_contract`
(`TranscendentalSyntaxMathlib/ContractionSystems/TypedSets.lean`); `pairs_smul`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `classOf`, `classOf_smul`,
`ClassAlgebra`, `toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); and `avoidingSystem`
(`TranscendentalSyntaxMathlib/ContractionSystems/Witnesses.lean`). No core declaration is used.
-/

namespace Contraction

open Finset WitnessType

variable {k : Type*} [Field k] {Pos : Type*} [DecidableEq Pos]

section Weighted

variable {w : TypedSet WitnessType Pos → Finset (Sym2 Pos) → k}

/-- `[a⁺, a⁻]` on two distinct positions has one pair. -/
theorem pairs_plusMinus {p q : Pos} (hpq : p ≠ q) :
    (typedSetSystem k Pos w).pairs (plusMinus p q) = {s(p, q)} := by
  refine eq_singleton_iff_unique_mem.2 ⟨(typedSetSystem k Pos w).mem_pairs.2
    ((isMatchingOf_plusMinus hpq).1 _ (mem_singleton_self _)), fun P hP => ?_⟩
  have hP' := (typedSetSystem k Pos w).mem_pairs.1 hP
  obtain ⟨x, y⟩ := P
  have hxy : x ≠ y := fun h => hP'.1 (by rw [h, Sym2.mk_isDiag_iff])
  have hx := hP'.2.1 x (Sym2.mem_mk_left x y)
  have hy := hP'.2.1 y (Sym2.mem_mk_right x y)
  simp only [typedSetSystem_positions, plusMinus, TypedSet.union, TypedSet.single, mem_union,
    mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

/-- The pair of `[a⁺, a⁻]` has the symbol of `a`, the only symbol. -/
theorem edgeOn_plusMinus {p q : Pos} (hpq : p ≠ q) :
    (typedSetSystem k Pos w).EdgeOn Set.univ
      ((typedSetSystem k Pos w).edge (plusMinus p q) s(p, q)) := by
  refine ⟨(), Set.mem_univ _, ?_⟩
  rw [(typedSetSystem k Pos w).edgeSymbol_edge (C := plusMinus p q) (P := s(p, q))
    ((isMatchingOf_plusMinus hpq).1 _ (mem_singleton_self _)) (Sym2.mem_mk_left p q)]
  show WitnessType.sym (TypedSet.typ (plusMinus p q) p) = some ()
  simp [plusMinus, TypedSet.union, TypedSet.single, WitnessType.sym]

/-- `D_B [a⁺, a⁻]` contracts the one pair. -/
theorem contraction_plusMinus {p q : Pos} (hpq : p ≠ q) :
    (typedSetSystem k Pos w).contraction Set.univ (Finsupp.single (plusMinus p q) 1) =
      Finsupp.single ((plusMinus p q).erase (pairSupport {s(p, q)}))
        (w (plusMinus p q) {s(p, q)}) := by
  rw [LinearContractionSystem.contraction, LinearContractionSystem.selected,
    LinearContractionSystem.weighted_single, pairs_plusMinus hpq, sum_singleton,
    Set.indicator_of_mem (by exact edgeOn_plusMinus hpq), Pi.one_apply, one_smul,
    typedSetSystem_contract]

/-- `D_B` of a transport of `[a⁺, a⁻]` contracts the transported pair. -/
theorem contraction_smul_plusMinus (π : Equiv.Perm Pos) {p q : Pos} (hpq : p ≠ q) :
    (typedSetSystem k Pos w).contraction Set.univ (Finsupp.single (π • plusMinus p q) 1) =
      Finsupp.single ((π • plusMinus p q).erase (pairSupport {s(π p, π q)}))
        (w (π • plusMinus p q) {s(π p, π q)}) := by
  have hedge : (typedSetSystem k Pos w).edge (π • plusMinus p q) s(π p, π q) =
      (typedSetSystem k Pos w).edge (plusMinus p q) s(p, q) := by
    simp only [LinearContractionSystem.edge, Sym2.map_mk, typedSetSystem_typ, TypedSet.typ_smul,
      Equiv.symm_apply_apply]
  have he : (typedSetSystem k Pos w).EdgeOn Set.univ
      ((typedSetSystem k Pos w).edge (π • plusMinus p q) s(π p, π q)) := by
    rw [hedge]
    exact edgeOn_plusMinus hpq
  rw [LinearContractionSystem.contraction, LinearContractionSystem.selected,
    LinearContractionSystem.weighted_single, LinearContractionSystem.pairs_smul,
    pairs_plusMinus hpq, image_singleton, Sym2.map_mk, sum_singleton,
    Set.indicator_of_mem (by exact he), Pi.one_apply, one_smul, typedSetSystem_contract]

end Weighted

/-- **Without (C2), `D_B` is not defined on classes**: in the system in which only the sets of
pairs that avoid the position `p₀` contract, which satisfies (C1), (C3), (C4), (U) and (R) but not
(C2) (`avoidingSystem_axioms`), no operator on `Λ(𝕂)` sends every class `[C]` to `∑_P [C/P]`
(Definition 3.7, ALG-015). The configuration `[a⁺, a⁻]` on `p, q` contracts to the empty typed set,
and its transport to `p₀, q`, in the same class, contracts to `0`. -/
theorem avoidingSystem_not_exists_classContraction {p q p₀ : Pos} (hpq : p ≠ q) (hp : p ≠ p₀)
    (hq : q ≠ p₀) :
    ¬ ∃ T : Module.End k (avoidingSystem k Pos p₀).ClassAlgebra, ∀ C,
      T (MonoidAlgebra.single ((avoidingSystem k Pos p₀).classOf C) 1) =
        (avoidingSystem k Pos p₀).toClassAlgebra
          ((avoidingSystem k Pos p₀).contraction Set.univ (Finsupp.single C 1)) := by
  rintro ⟨T, hT⟩
  have h1 : (avoidingSystem k Pos p₀).contraction Set.univ (Finsupp.single (plusMinus p q) 1) =
      Finsupp.single ((plusMinus p q).erase {p, q}) 1 := by
    have h := contraction_plusMinus (k := k)
      (w := fun _ N => if p₀ ∈ pairSupport N then 0 else 1) hpq
    simp only [pairSupport_singleton, Sym2.toFinset_mk_eq, mem_insert, mem_singleton,
      hp.symm, hq.symm, or_self, ↓reduceIte] at h
    exact h
  have h2 : (avoidingSystem k Pos p₀).contraction Set.univ
      (Finsupp.single (Equiv.swap p p₀ • plusMinus p q) 1) = 0 := by
    have h := contraction_smul_plusMinus (k := k)
      (w := fun _ N => if p₀ ∈ pairSupport N then 0 else 1) (Equiv.swap p p₀) hpq
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpq.symm hq] at h
    simp only [pairSupport_singleton, Sym2.toFinset_mk_eq, mem_insert, mem_singleton, true_or,
      ↓reduceIte, Finsupp.single_zero] at h
    exact h
  have hc := hT (Equiv.swap p p₀ • plusMinus p q)
  rw [LinearContractionSystem.classOf_smul, hT (plusMinus p q), h1, h2, map_zero,
    LinearContractionSystem.toClassAlgebra_single] at hc
  exact one_ne_zero (MonoidAlgebra.single_eq_zero.1 hc)

end Contraction
