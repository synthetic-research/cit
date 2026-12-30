import TranscendentalSyntaxMathlib.ContractionSystems.ClassSeries
import TranscendentalSyntaxMathlib.ContractionSystems.OrderTwoOperators
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Operator

/-!
# The laws of contraction on the series, in stellar resolution without labels

Paper II (Algebra) at main 67ceca11, the closing sentence of Proposition 3.13, *Laws of
contraction* (ALG-020): in stellar resolution without labels, the configuration algebra `Alg` of
Definition 2.7 (ALG-008) with its contraction operator `D_A`, (2) holds with the completeness
projection, and (3) holds for `G ∈ Free{A}[[z]]`, the series whose coefficients are combinations
of `A`-free configurations. The operators act on the series `Alg[[z]]` coefficientwise. On `Alg`,
the laws are `contraction_comm`, `closure_comp_contraction` and `contraction_mul_of_mem_free`
(`Lists/ConfigurationAlgebra/Operator.lean`).

* (1) on the series: `coefficientwise_contraction_comm`.
* (2) on the series, with the completeness projection `π_A` (`closure`):
  `coefficientwise_closure_contraction_comm`, for disjoint `A` and `B`.
* (3) on `Alg`, the bracket: `fusionBracket_contraction_eq_zero_of_mem_free`, `{x, g}_A = 0` for
  `A`-free `g`, since `D_A(x g) = D_A(x) g` and `D_A(g) = 0`
  (`contraction_eq_zero_of_mem_free`). On the series:
  `coefficientwise_contraction_mul_of_mem_free`, `coefficientwise_contraction_eq_zero_of_mem_free`
  and `fusionBracket_coefficientwise_contraction_eq_zero_of_mem_free`.

The package declarations used are `ConfigurationAlgebra`, `closure` and `freeSubmodule`
(`Lists/ConfigurationAlgebra/Algebra.lean`); `contraction`, `contraction_comm`, `closureMap`,
`closure_comp_contraction`, `contraction_mul_of_mem_free` and `contraction_eq_zero_of_mem_free`
(`Lists/ConfigurationAlgebra/Operator.lean`); `coefficientwise`, `coeff_coefficientwise` and
`coefficientwise_comm_of_commute` (`ContractionSystems/MultiplicityOperators.lean`);
`fusionBracket` (`ContractionSystems/OrderTwoOperators.lean`); and `seriesIn` and
`coefficientwise_mul_eq_iff` (`ContractionSystems/ClassSeries.lean`). No core declaration is used.
-/

namespace Contraction

open PowerSeries MultiplicityOperators

universe u

variable (k : Type*) [Field k] {Symbol : Type u}

/-- **Proposition 3.13(1) on the series, in stellar resolution without labels** (Paper II
(Algebra) at main 67ceca11, ALG-020): `D_A D_B = D_B D_A` on `Alg[[z]]`, applied
coefficientwise. -/
theorem coefficientwise_contraction_comm (A B : Set Symbol)
    (F : PowerSeries (ConfigurationAlgebra k Symbol)) :
    coefficientwise (contraction k A) (coefficientwise (contraction k B) F) =
      coefficientwise (contraction k B) (coefficientwise (contraction k A) F) :=
  coefficientwise_comm_of_commute (contraction_comm k A B) F

/-- **Proposition 3.13(2) on the series, in stellar resolution without labels, with the
completeness projection** (Paper II (Algebra) at main 67ceca11, ALG-020): `π_A D_B = D_B π_A` on
`Alg[[z]]`, applied coefficientwise, for disjoint `A` and `B`. -/
theorem coefficientwise_closure_contraction_comm {A B : Set Symbol} (hAB : Disjoint A B)
    (F : PowerSeries (ConfigurationAlgebra k Symbol)) :
    coefficientwise (closureMap k A) (coefficientwise (contraction k B) F) =
      coefficientwise (contraction k B) (coefficientwise (closureMap k A) F) :=
  coefficientwise_comm_of_commute (closure_comp_contraction k hAB) F

/-- **Proposition 3.13(3), the bracket, in stellar resolution without labels** (Paper II
(Algebra) at main 67ceca11, ALG-020): `{x, g}_A = 0` for every `x ∈ Alg` and every `A`-free
`g`. -/
theorem fusionBracket_contraction_eq_zero_of_mem_free {A : Set Symbol}
    (x : ConfigurationAlgebra k Symbol) {g : ConfigurationAlgebra k Symbol}
    (hg : g ∈ freeSubmodule k A) : fusionBracket (contraction k A) x g = 0 := by
  rw [fusionBracket, contraction_mul_of_mem_free k x hg, contraction_eq_zero_of_mem_free k hg,
    mul_zero, sub_zero, sub_self]

/-- **Proposition 3.13(3), the module law, on the series, in stellar resolution without labels**
(Paper II (Algebra) at main 67ceca11, ALG-020): `D_A(F G) = D_A(F) G` for every series `F` and
every `G ∈ Free{A}[[z]]`. -/
theorem coefficientwise_contraction_mul_of_mem_free {A : Set Symbol}
    (F : PowerSeries (ConfigurationAlgebra k Symbol))
    {G : PowerSeries (ConfigurationAlgebra k Symbol)} (hG : G ∈ seriesIn (freeSubmodule k A)) :
    coefficientwise (contraction k A) (F * G) = coefficientwise (contraction k A) F * G :=
  (coefficientwise_mul_eq_iff (V := ⊤)).2 (fun x _ _ hy => contraction_mul_of_mem_free k x hy) F
    (fun _ => Submodule.mem_top) G hG

/-- `D_A(G) = 0` for every `G ∈ Free{A}[[z]]`, applied coefficientwise. -/
theorem coefficientwise_contraction_eq_zero_of_mem_free {A : Set Symbol}
    {G : PowerSeries (ConfigurationAlgebra k Symbol)} (hG : G ∈ seriesIn (freeSubmodule k A)) :
    coefficientwise (contraction k A) G = 0 := by
  ext n
  rw [coeff_coefficientwise, contraction_eq_zero_of_mem_free k (hG n), map_zero]

/-- **Proposition 3.13(3), the bracket, on the series, in stellar resolution without labels**
(Paper II (Algebra) at main 67ceca11, ALG-020): `{F, G}_A = 0` for every series `F` and every
`G ∈ Free{A}[[z]]`. -/
theorem fusionBracket_coefficientwise_contraction_eq_zero_of_mem_free {A : Set Symbol}
    (F : PowerSeries (ConfigurationAlgebra k Symbol))
    {G : PowerSeries (ConfigurationAlgebra k Symbol)} (hG : G ∈ seriesIn (freeSubmodule k A)) :
    fusionBracket (coefficientwise (contraction k A)) F G = 0 := by
  rw [fusionBracket, coefficientwise_contraction_mul_of_mem_free k F hG,
    coefficientwise_contraction_eq_zero_of_mem_free k hG, mul_zero, sub_zero, sub_self]

end Contraction
