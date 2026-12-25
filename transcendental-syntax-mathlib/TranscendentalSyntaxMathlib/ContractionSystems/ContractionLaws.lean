import TranscendentalSyntaxMathlib.ContractionSystems.AveragedValues
import TranscendentalSyntaxMathlib.ContractionSystems.ModuleLawSeries

/-!
# The laws of contraction

Paper II (Algebra) at main 67ceca11, Proposition 3.13, *Laws of contraction* (ALG-020), in every
linear contraction system (Definition 3.1, ALG-013) that satisfies the standing axiom (C2), with
infinitely many positions, so that the configuration algebra `Λ(𝕂)` is an algebra: on `Λ(𝕂)` and
on its series `Λ(𝕂)[[z]]`, where the operators act coefficientwise. Also the sentence of
Proposition 3.14, *Matching identity* (ALG-021), on `D_B`: its sums run over the matchings on `B`,
each with the mark `1`.

* (1), *contraction commutes with itself*: under (C1) and (C4), `D_B D_{B'} = D_{B'} D_B` on
  `Λ(𝕂)[[z]]` (`coefficientwise_classContraction_comm`), from the same law on `Λ(𝕂)`
  (`commute_classContraction`).
* (2), *projection and contraction*: under (C1), `cp_{B,R} D_{B'} = D_{B'} cp_{B,R}` when `B` and
  `B'` are disjoint, on `Λ(𝕂)` (`commute_classProject_classContraction`) and on `Λ(𝕂)[[z]]`
  (`coefficientwise_classProject_classContraction_comm`): a pair on `B'` has its symbol outside
  `B`, so the closing sentence of Lemma 5.5 (ALG-046), `commute_classProject_selected`, applies.
* (3), *what is off `B` is left alone*: under (C3), for `G` off `B`, `D_B(F G) = D_B(F) G` and
  `{F, G}_B = 0`. An element of `Λ(𝕂)` is off `B` when it lies in the span of the classes with no
  position on `B` (`noPositionAlgebra`), and a series when each coefficient does. On two
  configurations on disjoint positions, the second with no position on `B`, every pair on `B` of
  the product lies in the first factor, so (C3) gives the law
  (`contraction_mulRight_single_of_noPositionOn`); it passes to classes
  (`classContraction_single_mul_single_of_noPositionOn`), to `Λ(𝕂)`
  (`classContraction_mul_of_noPositionOn`) and to the series
  (`coefficientwise_classContraction_mul_of_noPositionOn`). With `F = 1` it gives `D_B(G) = 0`
  (`classContraction_eq_zero_of_noPositionOn`,
  `coefficientwise_classContraction_eq_zero_of_noPositionOn`), and the bracket vanishes
  (`fusionBracket_classContraction_eq_zero_of_noPositionOn`,
  `fusionBracket_coefficientwise_classContraction_eq_zero_of_noPositionOn`).
* Proposition 3.14 for `D_B`: under (C1), `(D_B^n / n!) [C]` and `e^{D_B} [C]` are the sums of the
  averaged values `val(C, N)` over the matchings `N` of `C` on `B`, with `n` pairs and in all
  (`inv_factorial_smul_classContraction_pow`, `locExp_classContraction_single`): the mark of
  `D_B` gives a matching the product `1` when all its pairs are on `B` and `0` otherwise
  (`markProd_indicator_smul`).

The package declarations used are `LinearContractionSystem` with `positions_mul` and
`typ_mul_right` (`ContractionSystems/ContractionSystem.lean`); `pairs`, `mem_pairs`, `edge`,
`EdgeOn`, `edge_mem_iff`, `sym_eq_of_edgeSymbol_eq_some`, `weighted`, `selected` and
`contraction` (`ContractionSystems/SelectedContractions.lean`); `NoPositionOn` and
`weighted_mulRight_single` (`ContractionSystems/ModuleLaw.lean`); `classOf`, `classOf_mul_classOf`,
`exists_classOf_eq`, `classOf_rep`, `ClassAlgebra` and `toClassAlgebra`
(`ContractionSystems/ClassAlgebra.lean`); `classContraction`, `classContraction_single` and
`toClassAlgebra_mulRight_contraction` (`ContractionSystems/ContractionOrderTwo.lean`);
`classContraction_eq_classWeighted`, `commute_classContraction`, `classContraction_apply_one` and
`classProject` (`ContractionSystems/ContractionFlow.lean`); `commute_classProject_selected`
(`ContractionSystems/SelectionLaw.lean`); `seriesIn`, `coefficientwise_mul_eq_iff` and
`rep_classOf_iff` (`ContractionSystems/ClassSeries.lean`); `noPositionAlgebra`,
`noPositionOn_smul_iff` and `algebra_module_law_of_single`
(`ContractionSystems/ModuleLawSeries.lean`); `matchings`, `mem_matchings`, `markProd`,
`averagedValue`, `inv_factorial_smul_classWeighted_pow` and `locExp_classWeighted_single`
(`ContractionSystems/AveragedValues.lean`); `coefficientwise`, `coeff_coefficientwise` and
`coefficientwise_comm_of_commute` (`ContractionSystems/MultiplicityOperators.lean`);
`fusionBracket` (`ContractionSystems/OrderTwoOperators.lean`); and `locExp`
(`Algebra/Exponential.lean`). No core declaration is used.
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## Proposition 3.14 for `D_B` -/

open Classical in
/-- The mark of `D_B`, `1` on the pairs on `B` and `0` on the others, gives a matching the product
`1` when all its pairs are on `B` and `0` otherwise. -/
theorem markProd_indicator_smul {M : Type*} [AddCommMonoid M] [Module k M] (B : Set Sym) (C : Conf)
    (N : Finset (Sym2 Pos)) (x : M) :
    K.markProd ({e | K.EdgeOn B e}.indicator 1) C N • x =
      if ∀ P ∈ N, K.EdgeOn B (K.edge C P) then x else 0 := by
  split_ifs with h
  · rw [markProd, prod_eq_one fun P hP => by rw [Set.indicator_of_mem (h P hP), Pi.one_apply],
      one_smul]
  · obtain ⟨P, hP, hPB⟩ := not_forall₂.1 h
    have h0 : {e | K.EdgeOn B e}.indicator (1 : Sym2 Ty → k) (K.edge C P) = 0 :=
      Set.indicator_of_notMem hPB _
    rw [markProd, prod_eq_zero hP h0, zero_smul]

open Classical in
/-- **Proposition 3.14 for `D_B`** (Paper II (Algebra) at main 67ceca11, ALG-021), for the `n`-th
power, in `Λ(𝕂)`: under (C1) and the standing axiom (C2), `(D_B^n / n!) [C]` is the sum of the
averaged values `val(C, N)` over the matchings `N` of `C` on `B` with `n` pairs. -/
theorem inv_factorial_smul_classContraction_pow (h1 : K.TypesKept) (h2 : K.Natural) (B : Set Sym)
    (n : ℕ) (C : Conf) :
    ((n.factorial : k)⁻¹) • (K.classContraction B ^ n) (K.toClassAlgebra (Finsupp.single C 1)) =
      ∑ N ∈ K.matchings C with N.card = n ∧ ∀ P ∈ N, K.EdgeOn B (K.edge C P),
        K.averagedValue C N := by
  rw [classContraction_eq_classWeighted, K.inv_factorial_smul_classWeighted_pow h1 h2, sum_filter,
    sum_filter]
  refine sum_congr rfl fun N _ => ?_
  rw [K.markProd_indicator_smul, ite_and]

open Classical in
/-- **Proposition 3.14 for `D_B`, in total** (Paper II (Algebra) at main 67ceca11, ALG-021), in
`Λ(𝕂)`: under (C1) and the standing axiom (C2), `e^{D_B} [C]` is the sum of the averaged values
`val(C, N)` over the matchings `N` of `C` on `B`. -/
theorem locExp_classContraction_single (h1 : K.TypesKept) (h2 : K.Natural) (B : Set Sym)
    (C : Conf) :
    locExp (K.classContraction B) (K.toClassAlgebra (Finsupp.single C 1)) =
      ∑ N ∈ K.matchings C with ∀ P ∈ N, K.EdgeOn B (K.edge C P), K.averagedValue C N := by
  rw [classContraction_eq_classWeighted, K.locExp_classWeighted_single h1 h2, sum_filter]
  exact sum_congr rfl fun N _ => K.markProd_indicator_smul B C N _

/-! ## Proposition 3.13(3) on configurations -/

/-- Under (C3), if `G` has no position on `B` and its positions are disjoint from those of `D`,
then every pair on `B` of `D G` lies in `D`, so `D_B (D G) = D_B(D) G` on formal combinations of
configurations. -/
theorem contraction_mulRight_single_of_noPositionOn (h3 : K.Local) {B : Set Sym} {D G : Conf}
    (hd : Disjoint (K.positions D) (K.positions G)) (hG : K.NoPositionOn B G) :
    K.contraction B (Finsupp.single (K.mul D G) 1) =
      K.mulRight G (K.contraction B (Finsupp.single D 1)) := by
  refine K.weighted_mulRight_single h3 hd fun P hP hw p hp => ?_
  have hon : K.EdgeOn B (K.edge (K.mul D G) P) := by
    by_contra h
    exact hw (Set.indicator_of_notMem h _)
  obtain ⟨f, hfB, hf⟩ := hon
  have hpM := ((K.mem_pairs).1 hP).2.1 p hp
  rw [K.positions_mul hd, mem_union] at hpM
  rcases hpM with hpM | hpM
  · exact hpM
  · exfalso
    apply hG p hpM
    rw [← K.typ_mul_right hd hpM]
    exact ⟨f, hfB, K.sym_eq_of_edgeSymbol_eq_some hf ((K.edge_mem_iff).2 ⟨p, hp, rfl⟩)⟩

variable [Infinite Pos]

/-- On two classes on disjoint positions, the second with no position on `B`, under (C3):
`D_B([D] [G]) = D_B([D]) [G]`. -/
theorem classContraction_single_mul_single_of_noPositionOn (h2 : K.Natural) (h3 : K.Local)
    {B : Set Sym} {D G : Conf} (hd : Disjoint (K.positions D) (K.positions G))
    (hG : K.NoPositionOn B G) :
    K.classContraction B
        (MonoidAlgebra.single (K.classOf D) 1 * MonoidAlgebra.single (K.classOf G) 1) =
      K.classContraction B (MonoidAlgebra.single (K.classOf D) 1) *
        MonoidAlgebra.single (K.classOf G) 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul, K.classOf_mul_classOf hd,
    K.classContraction_single h2, K.classContraction_single h2, one_smul, one_smul,
    K.contraction_mulRight_single_of_noPositionOn h3 hd hG,
    K.toClassAlgebra_mulRight_contraction B hd]

/-! ## Proposition 3.13 on `Λ(𝕂)` -/

/-- **Proposition 3.13(3), the module law, on `Λ(𝕂)`** (Paper II (Algebra) at main 67ceca11,
ALG-020): under (C3) and the standing axiom (C2), with infinitely many positions,
`D_B(x y) = D_B(x) y` for every `x ∈ Λ(𝕂)` and every `y` off `B`. -/
theorem classContraction_mul_of_noPositionOn (h2 : K.Natural) (h3 : K.Local) {B : Set Sym}
    (x : K.ClassAlgebra) {y : K.ClassAlgebra} (hy : y ∈ K.noPositionAlgebra B) :
    K.classContraction B (x * y) = K.classContraction B x * y := by
  refine K.algebra_module_law_of_single (t := Set.univ) (fun c _ d hd => ?_)
    (fun _ _ => Set.mem_univ _) hy
  obtain ⟨D, hdisj, rfl⟩ := K.exists_classOf_eq (K.rep c) d
  have hD : K.NoPositionOn B D :=
    (K.rep_classOf_iff (fun π C => K.noPositionOn_smul_iff π C) D).1 hd
  rw [← K.classOf_rep c]
  exact K.classContraction_single_mul_single_of_noPositionOn h2 h3 hdisj hD

/-- **Proposition 3.13(3) on `Λ(𝕂)`**: under (C3) and (C2), `D_B(y) = 0` for every `y` off `B`,
the module law at `x = 1`. -/
theorem classContraction_eq_zero_of_noPositionOn (h2 : K.Natural) (h3 : K.Local) {B : Set Sym}
    {y : K.ClassAlgebra} (hy : y ∈ K.noPositionAlgebra B) : K.classContraction B y = 0 := by
  have h := K.classContraction_mul_of_noPositionOn h2 h3 1 hy
  rwa [one_mul, K.classContraction_apply_one, zero_mul] at h

/-- **Proposition 3.13(3), the bracket, on `Λ(𝕂)`** (Paper II (Algebra) at main 67ceca11,
ALG-020): under (C3) and (C2), `{x, y}_B = 0` for every `x ∈ Λ(𝕂)` and every `y` off `B`. -/
theorem fusionBracket_classContraction_eq_zero_of_noPositionOn (h2 : K.Natural) (h3 : K.Local)
    {B : Set Sym} (x : K.ClassAlgebra) {y : K.ClassAlgebra} (hy : y ∈ K.noPositionAlgebra B) :
    fusionBracket (K.classContraction B) x y = 0 := by
  rw [fusionBracket, K.classContraction_mul_of_noPositionOn h2 h3 x hy,
    K.classContraction_eq_zero_of_noPositionOn h2 h3 hy, mul_zero, sub_zero, sub_self]

/-- **Proposition 3.13(2) on `Λ(𝕂)`** (Paper II (Algebra) at main 67ceca11, ALG-020): under (C1)
and the standing axiom (C2), with infinitely many positions, `cp_{B,R} D_{B'} = D_{B'} cp_{B,R}`
when `B` and `B'` are disjoint, since a pair on `B'` has its symbol outside `B`. -/
theorem commute_classProject_classContraction (h1 : K.TypesKept) (h2 : K.Natural) (R : Set Ty)
    {B B' : Set Sym} (hBB' : Disjoint B B') :
    Commute (K.classProject R B).toLinearMap (K.classContraction B') := by
  rw [classContraction_eq_classWeighted]
  refine K.commute_classProject_selected h1 h2 fun e he _ => Or.inr fun hB => ?_
  obtain ⟨f, hf, hfe⟩ := he
  obtain ⟨f', hf', hf'e⟩ := hB
  rw [hfe, Option.some_inj] at hf'e
  subst hf'e
  exact Set.disjoint_left.1 hBB' hf' hf

/-! ## Proposition 3.13 on the series -/

/-- **Proposition 3.13(1) on `Λ(𝕂)[[z]]`** (Paper II (Algebra) at main 67ceca11, ALG-020): under
(C1), (C4) and the standing axiom (C2), with infinitely many positions, `D_B D_{B'} = D_{B'} D_B`,
applied coefficientwise. -/
theorem coefficientwise_classContraction_comm (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (B B' : Set Sym) (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.classContraction B) (coefficientwise (K.classContraction B') F) =
      coefficientwise (K.classContraction B') (coefficientwise (K.classContraction B) F) :=
  coefficientwise_comm_of_commute (K.commute_classContraction h1 h2 h4 B B') F

/-- **Proposition 3.13(2) on `Λ(𝕂)[[z]]`** (Paper II (Algebra) at main 67ceca11, ALG-020): under
(C1) and (C2), with infinitely many positions, `cp_{B,R} D_{B'} = D_{B'} cp_{B,R}`, applied
coefficientwise, when `B` and `B'` are disjoint. -/
theorem coefficientwise_classProject_classContraction_comm (h1 : K.TypesKept) (h2 : K.Natural)
    (R : Set Ty) {B B' : Set Sym} (hBB' : Disjoint B B') (F : PowerSeries K.ClassAlgebra) :
    coefficientwise (K.classProject R B).toLinearMap
        (coefficientwise (K.classContraction B') F) =
      coefficientwise (K.classContraction B')
        (coefficientwise (K.classProject R B).toLinearMap F) :=
  coefficientwise_comm_of_commute (K.commute_classProject_classContraction h1 h2 R hBB') F

/-- **Proposition 3.13(3), the module law, on `Λ(𝕂)[[z]]`** (Paper II (Algebra) at main 67ceca11,
ALG-020): under (C3) and (C2), with infinitely many positions, `D_B(F G) = D_B(F) G` for every
series `F` and every series `G` off `B`. -/
theorem coefficientwise_classContraction_mul_of_noPositionOn (h2 : K.Natural) (h3 : K.Local)
    {B : Set Sym} (F : PowerSeries K.ClassAlgebra) {G : PowerSeries K.ClassAlgebra}
    (hG : G ∈ seriesIn (K.noPositionAlgebra B)) :
    coefficientwise (K.classContraction B) (F * G) =
      coefficientwise (K.classContraction B) F * G :=
  (coefficientwise_mul_eq_iff (V := ⊤)).2
    (fun x _ _ hy => K.classContraction_mul_of_noPositionOn h2 h3 x hy) F
    (fun _ => Submodule.mem_top) G hG

/-- Under (C3) and (C2), `D_B(G) = 0` for every series `G` off `B`. -/
theorem coefficientwise_classContraction_eq_zero_of_noPositionOn (h2 : K.Natural) (h3 : K.Local)
    {B : Set Sym} {G : PowerSeries K.ClassAlgebra} (hG : G ∈ seriesIn (K.noPositionAlgebra B)) :
    coefficientwise (K.classContraction B) G = 0 := by
  ext n
  rw [coeff_coefficientwise, K.classContraction_eq_zero_of_noPositionOn h2 h3 (hG n), map_zero]

/-- **Proposition 3.13(3), the bracket, on `Λ(𝕂)[[z]]`** (Paper II (Algebra) at main 67ceca11,
ALG-020): under (C3) and (C2), with infinitely many positions, `{F, G}_B = 0` for every series `F`
and every series `G` off `B`. -/
theorem fusionBracket_coefficientwise_classContraction_eq_zero_of_noPositionOn (h2 : K.Natural)
    (h3 : K.Local) {B : Set Sym} (F : PowerSeries K.ClassAlgebra) {G : PowerSeries K.ClassAlgebra}
    (hG : G ∈ seriesIn (K.noPositionAlgebra B)) :
    fusionBracket (coefficientwise (K.classContraction B)) F G = 0 := by
  rw [fusionBracket, K.coefficientwise_classContraction_mul_of_noPositionOn h2 h3 F hG,
    K.coefficientwise_classContraction_eq_zero_of_noPositionOn h2 h3 hG, mul_zero, sub_zero,
    sub_self]

end LinearContractionSystem

end Contraction
