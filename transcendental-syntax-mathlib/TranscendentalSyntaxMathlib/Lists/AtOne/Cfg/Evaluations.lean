import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Interfaces
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Evaluations

/-!
# Partial evaluations in Cfg of the calculus, read in `Sym`

Paper III (Logic) at main 556a49f3, Definition 8.13 (LOG-453): the sums of points and of tests,
the outcome of a point against a test, and the four partial evaluations of Definition 4.9
(LOG-036), in Cfg of the calculus (`CalculusCfg Sym`, the series at 1 under the product, sorted),
read in `Sym` along placements of the ports in which the two factors of `R ⊗ S` go to disjoint
symbols. A sum is the product of the series, and an evaluation or an outcome is the expectation
`E_R` of a product. These are the lemmas of `Lists/AtOne/Prog/Evaluations.lean`, which hold over
every model of the rules of execution, read through `SortedCfgSeries.unsort`, which keeps the
product (`SortedCfgSeries.unsort_add`) and the expectation (`SortedCfgSeries.unsort_execute`).

* `CalculusCfg.toSym_sumOfPoints`, `CalculusCfg.toSym_sumOfTests`: `u · v` and `x · y`.
* `CalculusCfg.toSym_comp_scalar`: the outcome of `u` against `x` is `E_R[u · x]`.
* `CalculusCfg.toSym_evalLeft`, `CalculusCfg.toSym_evalRight`: a test `z` of `R ⊗ S` at a point
  `u` of `R` is the test `E_R[u · z]` of `S`, and at a point `v` of `S` the test `E_S[v · z]` of
  `R`.
* `CalculusCfg.toSym_coevalLeft`, `CalculusCfg.toSym_coevalRight`: a point `p` of `R ⊗ S` at a
  test `x` of `R` is the point `E_R[x · p]` of `S`, and at a test `y` of `S` the point
  `E_S[y · p]` of `R`.
* `CalculusCfg.toSym_liesOn` and `CalculusCfg.exists_toSym`: read in `Sym`, the morphisms
  `R → S` are the series under the product whose heads lie on `R* ⊗ S`, as those of Prog of the
  calculus are (`CalculusProg.toSym_liesOn`, `CalculusProg.exists_toSym`, through
  `CalculusCfg.toSym_eq`).

It uses `CalculusCfg.toSym`, `CalculusCfg.toSym_eq`, `CalculusCfg.homEquiv`,
`SortedCfgSeries.unsort_add`, `SortedCfgSeries.unsort_execute` (`Lists/AtOne/Cfg/`),
`CalculusProg.toSym_liesOn`, `CalculusProg.exists_toSym` (`Lists/AtOne/Prog/Calculus.lean`), and
the placements and readings of `Lists/AtOne/Prog/Evaluations.lean`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Contraction.Logic
open Contraction.Logic.Prog (unitIn pointIn testIn scalarIn tensorIn)
open Function (Embedding)

universe u

namespace CalculusCfg

variable {Sym : Type u} {R S P P' : CalculusCfg Sym}

/-! ## Sums and outcomes -/

/-- **The sum of points is their product** (Definition 8.13, `U · V`): read in `Sym`, the point
`I ≅ I ⊗ I → P ⊗ P'` of `u` and `v` is `u · v`. -/
theorem toSym_sumOfPoints (j : P.ports ↪ Sym) (j' : P'.ports ↪ Sym) (h : ∀ a b, j a ≠ j' b)
    (u : 𝟙_ (CalculusCfg Sym) ⟶ P) (v : 𝟙_ (CalculusCfg Sym) ⟶ P') :
    toSym (pointIn (tensorIn j j' h)) ((λ_ (𝟙_ (CalculusCfg Sym))).inv ≫ (u ⊗ₘ v)) =
      toSym (pointIn j) u * toSym (pointIn j') v := by
  unfold toSym
  rw [Prog.relabel_sumOfPoints, SortedCfgSeries.unsort_add]

/-- **The sum of tests is their product**: read in `Sym`, the test `P ⊗ P' → I ⊗ I ≅ I` of `x`
and `y` is `x · y`. -/
theorem toSym_sumOfTests (j : P.ports ↪ Sym) (j' : P'.ports ↪ Sym) (h : ∀ a b, j a ≠ j' b)
    (x : P ⟶ 𝟙_ (CalculusCfg Sym)) (y : P' ⟶ 𝟙_ (CalculusCfg Sym)) :
    toSym (testIn (tensorIn j j' h)) ((x ⊗ₘ y) ≫ (λ_ (𝟙_ (CalculusCfg Sym))).hom) =
      toSym (testIn j) x * toSym (testIn j') y := by
  unfold toSym
  rw [Prog.relabel_sumOfTests, SortedCfgSeries.unsort_add]

/-- **The outcome is an expectation** (Definition 8.1, `Z' ∘ Z := E_S[Z · Z']`): the outcome of a
point `u` against a test `x` of `P`, read in `Sym`, is `E_P[u · x]`. -/
theorem toSym_comp_scalar (j : P.ports ↪ Sym) (u : 𝟙_ (CalculusCfg Sym) ⟶ P)
    (x : P ⟶ 𝟙_ (CalculusCfg Sym)) :
    toSym scalarIn (u ≫ x) =
      CfgSeries.expect (Set.range j) (toSym (pointIn j) u * toSym (testIn j) x) := by
  unfold toSym
  rw [Prog.relabel_comp_scalar j, SortedCfgSeries.unsort_execute, SortedCfgSeries.unsort_add]

/-! ## Partial evaluations -/

/-- **A test at a point of the left factor** (Definition 8.13, `z ∘ (u ⊗ id)`): read in `Sym`,
the test `S ≅ I ⊗ S → R ⊗ S → I` of `S` is `E_R[u · z]`. -/
theorem toSym_evalLeft (j : R.ports ↪ Sym) (j' : S.ports ↪ Sym) (h : ∀ a b, j a ≠ j' b)
    (z : R ⊗ S ⟶ 𝟙_ (CalculusCfg Sym)) (u : 𝟙_ (CalculusCfg Sym) ⟶ R) :
    toSym (testIn j') ((λ_ S).inv ≫ u ▷ S ≫ z) =
      CfgSeries.expect (Set.range j)
        (toSym (pointIn j) u * toSym (testIn (tensorIn j j' h)) z) := by
  unfold toSym
  rw [Prog.relabel_evalLeft j j' h, SortedCfgSeries.unsort_execute, SortedCfgSeries.unsort_add]

/-- **A test at a point of the right factor** (Definition 8.13, `z ∘ (id ⊗ v)`): read in `Sym`,
the test `R ≅ R ⊗ I → R ⊗ S → I` of `R` is `E_S[v · z]`. -/
theorem toSym_evalRight (j : R.ports ↪ Sym) (j' : S.ports ↪ Sym) (h : ∀ a b, j a ≠ j' b)
    (z : R ⊗ S ⟶ 𝟙_ (CalculusCfg Sym)) (v : 𝟙_ (CalculusCfg Sym) ⟶ S) :
    toSym (testIn j) ((ρ_ R).inv ≫ R ◁ v ≫ z) =
      CfgSeries.expect (Set.range j')
        (toSym (pointIn j') v * toSym (testIn (tensorIn j j' h)) z) := by
  unfold toSym
  rw [Prog.relabel_evalRight j j' h, SortedCfgSeries.unsort_execute, SortedCfgSeries.unsort_add]

/-- **A point at a test of the left factor**: read in `Sym`, the point `I → R ⊗ S → I ⊗ S ≅ S`
of `S` is `E_R[x · p]`. -/
theorem toSym_coevalLeft (j : R.ports ↪ Sym) (j' : S.ports ↪ Sym) (h : ∀ a b, j a ≠ j' b)
    (p : 𝟙_ (CalculusCfg Sym) ⟶ R ⊗ S) (x : R ⟶ 𝟙_ (CalculusCfg Sym)) :
    toSym (pointIn j') (p ≫ x ▷ S ≫ (λ_ S).hom) =
      CfgSeries.expect (Set.range j)
        (toSym (testIn j) x * toSym (pointIn (tensorIn j j' h)) p) := by
  unfold toSym
  rw [Prog.relabel_coevalLeft j j' h, SortedCfgSeries.unsort_execute, SortedCfgSeries.unsort_add]

/-- **A point at a test of the right factor**: read in `Sym`, the point `I → R ⊗ S → R ⊗ I ≅ R`
of `R` is `E_S[y · p]`. -/
theorem toSym_coevalRight (j : R.ports ↪ Sym) (j' : S.ports ↪ Sym) (h : ∀ a b, j a ≠ j' b)
    (p : 𝟙_ (CalculusCfg Sym) ⟶ R ⊗ S) (y : S ⟶ 𝟙_ (CalculusCfg Sym)) :
    toSym (pointIn j) (p ≫ R ◁ y ≫ (ρ_ R).hom) =
      CfgSeries.expect (Set.range j')
        (toSym (testIn j') y * toSym (pointIn (tensorIn j j' h)) p) := by
  unfold toSym
  rw [Prog.relabel_coevalRight j j' h, SortedCfgSeries.unsort_execute, SortedCfgSeries.unsort_add]

/-! ## The morphisms read in `Sym` -/

/-- **Read in `Sym`, a morphism `R → S` lies on `R* ⊗ S`**: each head of a configuration of
nonzero weight is a port, with its sign in `R*` or in `S`. -/
theorem toSym_liesOn (i : R.ports ⊕ S.ports ↪ Sym) (f : R ⟶ S) :
    ∀ E, toSym i f E ≠ 0 → ∀ p ∈ E.heads, ∃ x, i x = p.2 ∧ p.1 = Prog.homSign R S x := by
  intro E hE p hp
  have hE' : CalculusProg.toSym (R := ⟨R.ports, R.sign⟩) (S := ⟨S.ports, S.sign⟩) i
      (homEquiv ⟨R.ports, R.sign⟩ ⟨S.ports, S.sign⟩ f) E ≠ 0 := hE
  exact CalculusProg.toSym_liesOn (R := ⟨R.ports, R.sign⟩) (S := ⟨S.ports, S.sign⟩) i _ E hE' hp

/-- **Every series under the product on `R* ⊗ S` is a morphism `R → S`**, read in `Sym`. -/
theorem exists_toSym (i : R.ports ⊕ S.ports ↪ Sym) {σ : CfgSeries Sym}
    (hσ : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, ∃ x, i x = p.2 ∧ p.1 = Prog.homSign R S x) :
    ∃ f : R ⟶ S, toSym i f = σ := by
  obtain ⟨g, hg⟩ := CalculusProg.exists_toSym (R := ⟨R.ports, R.sign⟩) (S := ⟨S.ports, S.sign⟩) i
    (σ := CfgSeries.toSeries σ) hσ
  refine ⟨(homEquiv ⟨R.ports, R.sign⟩ ⟨S.ports, S.sign⟩).symm g, ?_⟩
  have h := toSym_eq (R := ⟨R.ports, R.sign⟩) (S := ⟨S.ports, S.sign⟩) i
    ((homEquiv ⟨R.ports, R.sign⟩ ⟨S.ports, S.sign⟩).symm g)
  rw [Equiv.apply_symm_apply, hg] at h
  exact h

end CalculusCfg

end Contraction.AtOne
