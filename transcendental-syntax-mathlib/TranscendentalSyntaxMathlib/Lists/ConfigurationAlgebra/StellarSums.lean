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

* `ContractionSystem.symbolSelection_marks_eq_zero`: in every contraction system, a set of two
  types of which one is not on `A` has no mark in the selection `(A, R)`.
* `ContractionSystem.inert_symbolSelection` and `ContractionSystem.inertAgainst_symbolSelection`:
  so a groupoid `W` over `R_k` none of whose types is on `A` is inert for `(A, R)`, and inert
  against every groupoid `X` over `R_k`; these are the conditions of the corollary.
* `stellarSystem_execution_sum_cases`, `stellarSystem_sumLone_isEquivalence` and
  `stellarSystem_sumLone_keeps`: the last sentence. `Int_{(A,R)}(X + W)` is the disjoint union of
  `Int_{(A,R)}(X)` and of the lone instances of the objects of `W`, and the inclusion with `ι_W` is
  an equivalence over `R_k`, `Int_{(A,R)}(X) + W ≃ Int_{(A,R)}(X + W)`, that keeps weights and
  degrees.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`:
`GroupoidOver.inlOver` (`CharacterInvariance.lean`); `GroupoidOver.Bundled.sum`
(`GroupoidSums.lean`); `GroupoidOver.Bundled` with `Obj`, `groupoid` and `over`,
`GroupoidOver.proj`, `MapOver.functor` and `MapOver.Keeps` (`GroupoidsOver.lean`);
`IndexedFamily.Index` and `IndexedFamily.member` (`IndexedFamilies.lean`); and `Selection.marks` and
`Selection.required` (`Selections.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`:
`ContractionSystem` with the fields `Compl`, `typ`, `sym`, `transport` and `contract`,
`Configurations` with the fields `S` and `C` and its groupoid `instGroupoidConfigurations`,
`GroupoidOver`, and `Unmatched` with `Unmatched.emptyEquiv` (`PartialSystems.lean`); `Execution`
with `Execution.toMarked`, `fam`, `int` and `intMapObj` (`Families.lean`); `Marked.y` and `Marked.N`
(`MarkedMatchings.lean`); `typesOn`, `pairSym` with `pairSym_mk_of_compl` and
`pairSym_mk_of_not_compl`, `symbolSelection` and `Inert` (`Multiplicities.lean`); and
`InertAgainst`, `execution_sum_cases`, `sumLone`, `sumLone_keeps` and `sumLone_isEquivalence`
(`InertSurvivors.lean`). From `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `Label`
(`PlacedLabelledConfiguration.lean`); `StellarConfiguration` and `stellarSystem`
(`StellarSystem.lean`); and `StellarConfiguration.contract_empty` and `stellarSystem_natural`
(`StellarSystemAxioms.lean`). No core declaration is used.
-/

open CategoryTheory

open Contraction.GroupoidOver (inlOver)

universe u v x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type*} {Ty : Type*} {Conf : Type* → Type*} (K : ContractionSystem Sym Ty Conf)

/-- In every contraction system, a set of two types of which one is not on `A` has **no mark** in
the selection `(A, R)` (Paper I, Definition 4.7, STR-050). -/
theorem symbolSelection_marks_eq_zero (R : Set Ty) {A : Set Sym} {a : Ty}
    (ha : a ∉ K.typesOn A) (b : Ty) : (K.symbolSelection R A).marks s(a, b) = 0 := by
  classical
  by_cases h : K.Compl a b
  · rcases hs : K.sym a with _ | f
    · simp [symbolSelection, K.pairSym_mk_of_compl h, hs]
    · have hf : f ∉ A := fun hf => ha ⟨f, hf, hs⟩
      simp [symbolSelection, K.pairSym_mk_of_compl h, hs, hf]
  · simp [symbolSelection, K.pairSym_mk_of_not_compl h]

/-- A groupoid `W` over `R_k` none of whose types is on `A` is **inert** for the selection
`(A, R)` (Paper I, Lemma 4.19 and Corollary 4.23): `(A, R)` requires only types on `A`, and gives
no mark to a pair with a type of `W`. -/
theorem inert_symbolSelection (R : Set Ty) {A : Set Sym} {W : GroupoidOver K}
    (hW : ∀ (w : W.Obj) (r : (W.over.proj.obj w).S),
      K.typ (W.over.proj.obj w).C r ∉ K.typesOn A) :
    Inert (K.symbolSelection R A) W :=
  ⟨fun w r h => hW w r (Set.mem_of_mem_inter_right h),
    fun w _ r _ _ => K.symbolSelection_marks_eq_zero R (hW w r) _⟩

/-- A groupoid `W` over `R_k` none of whose types is on `A` is **inert against** every groupoid
`X` over `R_k` for the selection `(A, R)` (Paper I, Corollary 4.23). -/
theorem inertAgainst_symbolSelection (R : Set Ty) {A : Set Sym} {W : GroupoidOver K}
    (X : GroupoidOver K)
    (hW : ∀ (w : W.Obj) (r : (W.over.proj.obj w).S),
      K.typ (W.over.proj.obj w).C r ∉ K.typesOn A) :
    InertAgainst (K.symbolSelection R A) W X :=
  fun w _ r _ _ => K.symbolSelection_marks_eq_zero R (hW w r) _

end ContractionSystem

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
    (ContractionSystem.inertAgainst_symbolSelection _ R W hW)
    (ContractionSystem.inertAgainst_symbolSelection _ R X hW) Δ

/-- **Sums in stellar resolution** (Paper I at main 34894def, Corollary 4.23, STR-065, its last
sentence): when no label of `W` is a literal on `A`, the inclusion with `ι_W` is an equivalence
over `R_k`, `Int_{(A,R)}(X) + W ≃ Int_{(A,R)}(X + W)`, for every requirement `R`. -/
theorem stellarSystem_sumLone_isEquivalence
    (hW : ∀ (w : W.Obj) (r : (W.over.proj.obj w).S),
      (stellarSystem.{u, v} Symbol).typ (W.over.proj.obj w).C r ∉
        (stellarSystem.{u, v} Symbol).typesOn A) :
    (ContractionSystem.sumLone stellarSystem_natural stellarSystem_contract_empty (X := X)
      (ContractionSystem.inert_symbolSelection _ R hW)).functor.IsEquivalence :=
  ContractionSystem.sumLone_isEquivalence _ _ _
    (ContractionSystem.inertAgainst_symbolSelection _ R X hW)

/-- The inclusion with `ι_W` of `stellarSystem_sumLone_isEquivalence` **keeps weights and
degrees** (Paper I at main 34894def, Corollary 4.23, STR-065, its last sentence). -/
theorem stellarSystem_sumLone_keeps
    (hW : ∀ (w : W.Obj) (r : (W.over.proj.obj w).S),
      (stellarSystem.{u, v} Symbol).typ (W.over.proj.obj w).C r ∉
        (stellarSystem.{u, v} Symbol).typesOn A) :
    (ContractionSystem.sumLone stellarSystem_natural stellarSystem_contract_empty (X := X)
      (ContractionSystem.inert_symbolSelection _ R hW)).Keeps :=
  ContractionSystem.sumLone_keeps _ _ _

end Contraction
