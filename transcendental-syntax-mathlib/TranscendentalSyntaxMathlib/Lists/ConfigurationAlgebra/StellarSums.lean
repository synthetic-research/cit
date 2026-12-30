import TranscendentalSyntaxMathlib.ContractionSystems.InertSurvivors
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarSystemAxioms

/-!
# Sums in stellar resolution

Paper I (Structure) at main 34894def, Corollary 4.23 (STR-065), *Sums*, its last sentence: in
stellar resolution the corollary holds for the selection `(A, R)`, for every requirement `R`,
whenever no label of `W` is a literal on `A`.

Stellar resolution is `stellarSystem`, on Paper I's `R_c` on finite types of positions
(`StellarSystemAxioms.lean`). It satisfies (C2) (`stellarSystem_natural`) and `C/∅ = C` up to the
canonical bijection `Unmatched.emptyEquiv` (`stellarSystem_contract_empty`), the hypotheses of the
corollary. A label is a literal on `A` when it lies in `𝕋_A` (`ContractionSystem.typesOn`): it has
a symbol, that of its head (`Label.sym`), and the symbol is in `A`.

In every contraction system, a groupoid `W` over `R_k` none of whose types is on `A` is inert for
`(A, R)` and inert against every groupoid `X` over `R_k`, the conditions of the corollary
(`ContractionSystem.inert_symbolSelection` and `ContractionSystem.inertAgainst_symbolSelection`,
in `ContractionSystems/InertSurvivors.lean`).

* `stellarSystem_execution_sum_cases`, `stellarSystem_sumLone_isEquivalence` and
  `stellarSystem_sumLone_keeps`: the last sentence. `Int_{(A,R)}(X + W)` is the disjoint union of
  `Int_{(A,R)}(X)` and of the lone instances of the objects of `W`, and the inclusion with `ι_W` is
  an equivalence over `R_k`, `Int_{(A,R)}(X) + W ≃ Int_{(A,R)}(X + W)`, that keeps weights and
  degrees.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`:
`GroupoidOver.inlOver` (`CharacterInvariance.lean`); `GroupoidOver.Bundled.sum`
(`GroupoidSums.lean`); `GroupoidOver.Bundled` with `Obj`, `groupoid` and `over`,
`GroupoidOver.proj`, `MapOver.functor` and `MapOver.Keeps` (`GroupoidsOver.lean`); and
`IndexedFamily.Index` and `IndexedFamily.member` (`IndexedFamilies.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `ContractionSystem` with the fields `typ`,
`transport` and `contract`, `Configurations` with the fields `S` and `C` and its groupoid
`instGroupoidConfigurations`, `GroupoidOver`, and `Unmatched` with `Unmatched.emptyEquiv`
(`PartialSystems.lean`); `Execution` with `Execution.toMarked`, `fam`, `int` and `intMapObj`
(`Families.lean`); `Marked.y` and `Marked.N` (`MarkedMatchings.lean`); `typesOn` and
`symbolSelection` (`Multiplicities.lean`); and `inert_symbolSelection`,
`inertAgainst_symbolSelection`, `execution_sum_cases`, `sumLone`, `sumLone_keeps` and
`sumLone_isEquivalence` (`InertSurvivors.lean`). From
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `Label`
(`PlacedLabelledConfiguration.lean`); `StellarConfiguration` and `stellarSystem`
(`StellarSystem.lean`); and `StellarConfiguration.contract_empty` and `stellarSystem_natural`
(`StellarSystemAxioms.lean`). No core declaration is used.
-/

open CategoryTheory

open Contraction.GroupoidOver (inlOver)

universe u v x x'

namespace Contraction

variable {Symbol : Type u}

/-- `C/∅ = C` in stellar resolution, up to the canonical bijection `Unmatched.emptyEquiv`: the
hypothesis of Paper I, Corollary 4.23, besides (C2). -/
theorem stellarSystem_contract_empty ⦃S : Type v⦄ [Finite S]
    (C : StellarConfiguration.{u, v} Symbol S) :
    (stellarSystem.{u, v} Symbol).contract C ∅ =
      some ((stellarSystem.{u, v} Symbol).transport (Unmatched.emptyEquiv S) C) :=
  StellarConfiguration.contract_empty C

variable {R : Set (Label Symbol)} {A : Set Symbol}
  {X W : ContractionSystem.GroupoidOver.{v, max u v, u, u, max (v + 1) (max u v) x, max v x'}
    (stellarSystem.{u, v} Symbol)}

/-- **`Int_{(A,R)}(X + W)` is the disjoint union of `Int_{(A,R)}(X)` and of the lone instances of
the objects of `W`** in stellar resolution, when no label of `W` is a literal on `A` (Paper I at
main 34894def, Corollary 4.23, STR-065, its last sentence): an execution on `X + W` is the image of
one on `X` under `Int_{(A,R)}(inl)`, or one instance, on an object of `W`, with no pair. -/
theorem stellarSystem_execution_sum_cases
    (hW : ∀ (w : W.Obj) (r : (W.over.proj.obj w).S),
      (stellarSystem.{u, v} Symbol).typ (W.over.proj.obj w).C r ∉
        (stellarSystem.{u, v} Symbol).typesOn A)
    (Δ : ContractionSystem.Execution ((stellarSystem.{u, v} Symbol).symbolSelection R A)
      (X.sum W)) :
    (∃ Γ : ContractionSystem.Execution ((stellarSystem.{u, v} Symbol).symbolSelection R A) X,
        ContractionSystem.intMapObj (Y := X.sum W) (inlOver X.over W.over) stellarSystem_natural
          _ Γ = Δ) ∨
      ∃ (v₀ : Δ.toMarked.y.Index) (w : W.Obj), Δ.toMarked.y.member v₀ = Sum.inr w ∧
        (∀ v, v = v₀) ∧ Δ.toMarked.N = ∅ :=
  ContractionSystem.execution_sum_cases stellarSystem_natural
    (ContractionSystem.inertAgainst_symbolSelection R W hW)
    (ContractionSystem.inertAgainst_symbolSelection R X hW) Δ

/-- **Sums in stellar resolution** (Paper I at main 34894def, Corollary 4.23, STR-065, its last
sentence): when no label of `W` is a literal on `A`, the inclusion with `ι_W` is an equivalence
over `R_k`, `Int_{(A,R)}(X) + W ≃ Int_{(A,R)}(X + W)`, for every requirement `R`. -/
theorem stellarSystem_sumLone_isEquivalence
    (hW : ∀ (w : W.Obj) (r : (W.over.proj.obj w).S),
      (stellarSystem.{u, v} Symbol).typ (W.over.proj.obj w).C r ∉
        (stellarSystem.{u, v} Symbol).typesOn A) :
    (ContractionSystem.sumLone stellarSystem_natural stellarSystem_contract_empty (X := X)
      (ContractionSystem.inert_symbolSelection R hW)).functor.IsEquivalence :=
  ContractionSystem.sumLone_isEquivalence _ _ _
    (ContractionSystem.inertAgainst_symbolSelection R X hW)

/-- The inclusion with `ι_W` of `stellarSystem_sumLone_isEquivalence` **keeps weights and
degrees** (Paper I at main 34894def, Corollary 4.23, STR-065, its last sentence). -/
theorem stellarSystem_sumLone_keeps
    (hW : ∀ (w : W.Obj) (r : (W.over.proj.obj w).S),
      (stellarSystem.{u, v} Symbol).typ (W.over.proj.obj w).C r ∉
        (stellarSystem.{u, v} Symbol).typesOn A) :
    (ContractionSystem.sumLone stellarSystem_natural stellarSystem_contract_empty (X := X)
      (ContractionSystem.inert_symbolSelection R hW)).Keeps :=
  ContractionSystem.sumLone_keeps _ _ _

end Contraction
