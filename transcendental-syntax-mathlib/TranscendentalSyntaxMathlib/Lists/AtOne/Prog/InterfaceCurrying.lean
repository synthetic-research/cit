import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceEvaluations

/-!
# The point that names a morphism in the paper's own `Prog`

Paper III (Logic) at main 2edd31c7, Proposition 4.10(1) (LOG-037) and Theorem 4.11(2)
(LOG-038), for the paper's own `Prog` (`InterfaceProg Sym`, the interfaces in an infinite set
`Sym` of symbols): the point `curry (ρ ≫ f)` of `R ⊸ S = R* ⊗ S` that names a morphism
`f : R ⟶ S` is the cup of `R` followed by `R* ⊗ f` (`InterfaceProg.curry_rightUnitor_hom_comp`),
and, read along placements of the symbols of `R` and `S` in disjoint symbols, it has the series
of `f` (`InterfaceProg.relabel_cup_whiskerLeft`).

It comes from a theorem for Prog over any model of the rules: the cup of a pairing of `X` with
`Y`, followed by `X ⊗ f` for a morphism `f : Y ⟶ Z`, is `f` with each port of `Y` moved to its
partner in `X` (`Logic.Prog.coevaluation_whiskerLeft_series`), by bending in the wire calculus,
as for the caps of `Lists/AtOne/Prog/InterfaceDuals.lean`; and from the monoidal functor
`InterfaceProg.toCalculus`, which carries the cup of `R` to the cup of the pairing of `R*` with
`R` through its unit and tensor maps, made of wires (`InterfaceProg.εIso_comp_cup_whiskerLeft`).
`Lists/AtOne/Logic/ProgSlackTensor.lean` uses it for the points of the internal hom.

Package declarations used: `Logic.Prog`, `Logic.Prog.Hom.liesOn`, `Logic.Prog.Hom.series`,
`Logic.Prog.compSeries`, `Logic.Prog.comp_def`, `Logic.Prog.id_eq_wires`, `Logic.Prog.leftIn`,
`Logic.Prog.ports`, `Logic.Prog.relabel_inl_comp`, `Logic.Prog.rightIn`, `Logic.Prog.sign`,
`Logic.Prog.wireSeries`, `Logic.Prog.wires` (from `ExecutionRules/Category.lean`);
`Logic.Prog.Pairing`, `Logic.Prog.Pairing.ofDual`, `Logic.Prog.Pairing.sign_apply`,
`Logic.Prog.Pairing.toEquiv`, `Logic.Prog.coevaluation`, `Logic.Prog.coevaluation_series` (from
`ExecutionRules/Duality.lean`); `Logic.Prog.tensorHom_series`, `Logic.Prog.unit`,
`Logic.Prog.whiskerLeft_def` (from `ExecutionRules/Monoidal.lean`); `Logic.ExecutionRules`,
`Logic.ExecutionRules.HasLiteral`, `Logic.ExecutionRules.relabel`,
`Logic.ExecutionRules.relabel_congr`, `Logic.ExecutionRules.relabel_injective`,
`Logic.ExecutionRules.relabel_relabel`, `Logic.ExecutionRules.relabel_signedWire`,
`Logic.ExecutionRules.wire`, `Logic.signedWire`, `Logic.signedWire_flip`, `Logic.sumElimEmbedding`
(from `ExecutionRules/Rules.lean`); `CalculusProg` (from `Lists/AtOne/Prog/Calculus.lean`);
`Logic.Prog.pointIn`, `Logic.Prog.tensorIn` (from `Lists/AtOne/Prog/Evaluations.lean`);
`InterfaceProg.pointAt`, `InterfaceProg.relabel_comp_μIso`, `InterfaceProg.relabel_series_of_eq`,
`InterfaceProg.tensorAt` (from `Lists/AtOne/Prog/InterfaceEvaluations.lean`); `Interface`,
`Interface.symbols`, `Interface.toProg`, `InterfaceProg`, `InterfaceProg.dual`,
`InterfaceProg.toCalculus`, `InterfaceProg.εIso`, `InterfaceProg.μIso` (from
`Lists/AtOne/Prog/Interfaces.lean`); `Logic.ExecutionRules.execute_bend` (from
`Lists/AtOne/Prog/Trace.lean`).

Core declarations used: `Sign`, `Sign.flip`, `Sign.flip_flip`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Function
open TranscendentalSyntax (Sign)

universe u v

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {X Y : Prog Series}

open ExecutionRules

/-- The ports of `Y ⊕ Z` sent into `I ⊕ (X ⊗ Z)`: each port of `Y` to its partner in `X`, those
of `Z` to the factor `Z`. -/
def bendCup (p : Pairing X Y) (Z : Prog Series) :
    Y.ports ⊕ Z.ports ↪ (unit : Prog Series).ports ⊕ (X ⊗ Z).ports where
  toFun
    | Sum.inl y => Sum.inr (Sum.inl (p.toEquiv.symm y))
    | Sum.inr z => Sum.inr (Sum.inr z)
  inj' := by
    rintro (y | z) (y' | z') h
    · exact congrArg Sum.inl
        (p.toEquiv.symm.injective (Sum.inl_injective (Sum.inr_injective h)))
    · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective h))

/-- **The cup of a pairing bends the domain**: for a pairing of `X` with `Y` and a morphism
`f : Y → Z`, the composite `I → X ⊗ Y → X ⊗ Z` of the cup of the pairing and `X ⊗ f` is `f`
with each port of `Y` moved to its partner in `X`. -/
theorem coevaluation_whiskerLeft_series (p : Pairing X Y) {Z : Prog Series} (f : Y ⟶ Z) :
    ((coevaluation p : unit ⟶ X ⊗ Y) ≫ X ◁ f).series = relabel (bendCup p Z) f.series := by
  let k : Y.ports ⊕ Z.ports ↪ ((unit : Prog Series).ports ⊕ (X ⊗ Z).ports) ⊕ (X ⊗ Y).ports :=
    (Embedding.sumMap Embedding.inr Embedding.inr).trans (rightIn unit (X ⊗ Y) (X ⊗ Z))
  let a : X.ports ↪ ((unit : Prog Series).ports ⊕ (X ⊗ Z).ports) ⊕ (X ⊗ Y).ports :=
    ⟨fun x => Sum.inl (Sum.inr (Sum.inl x)), fun _ _ h =>
      Sum.inl_injective (Sum.inr_injective (Sum.inl_injective h))⟩
  let b : X.ports ↪ ((unit : Prog Series).ports ⊕ (X ⊗ Z).ports) ⊕ (X ⊗ Y).ports :=
    ⟨fun x => Sum.inr (Sum.inl x), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩
  let j : PEmpty ⊕ X.ports ↪ Y.ports ⊕ Z.ports :=
    sumElimEmbedding Embedding.ofIsEmpty (p.toEquiv.toEmbedding.trans Embedding.inl)
      fun e _ => e.elim
  have hj : ∀ x, j (Sum.inr x) = Sum.inl (p.toEquiv x) := fun _ => rfl
  have hs : ∀ t s', HasLiteral f.series (j t) s' →
      s' = (Sum.elim (fun e : PEmpty => e.elim) (fun x => (X.sign x).flip) t).flip := by
    rintro (e | x) s' h
    · exact e.elim
    · rw [Sum.elim_inr, ← p.sign_apply]
      rw [hj] at h
      exact f.liesOn _ _ h
  have hbend := execute_bend f.series (fun e : PEmpty => e.elim) (fun x => (X.sign x).flip) j hs
    k Embedding.ofIsEmpty a b
    (fun _ t => t.elim)
    (by
      rintro (y | z) t h
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl (Sum.inr_injective (Sum.inl_injective h)))
    (by
      rintro (y | z) t h
      · exact Sum.inr_ne_inl (Sum.inr_injective h)
      · exact Sum.inl_ne_inr h)
    (fun e => e.elim) (fun e => e.elim) (fun _ _ h => Sum.inl_ne_inr h)
    ((bendCup p Z).trans Embedding.inl) (fun e => e.elim)
    (fun x => by
      show Sum.inl (Sum.inr (Sum.inl (p.toEquiv.symm (p.toEquiv x)))) =
        Sum.inl (Sum.inr (Sum.inl x))
      rw [Equiv.symm_apply_apply])
    (by
      rintro (y | z) hy
      · refine absurd ⟨Sum.inr (p.toEquiv.symm y), ?_⟩ hy
        rw [hj, Equiv.apply_symm_apply]
      · rfl)
  simp only [Fintype.sum_empty, zero_add] at hbend
  have hA : relabel (leftIn unit (X ⊗ Y) (X ⊗ Z)) (coevaluation p).series =
      ∑ x, signedWire wire (X.sign x).flip (b x) (k (j (Sum.inr x))) := by
    rw [coevaluation_series, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [relabel_signedWire, ← signedWire_flip wire (X.sign x)]
    rfl
  have hC : relabel (rightIn unit (X ⊗ Y) (X ⊗ Z)) (X ◁ f).series =
      ∑ x, signedWire wire (X.sign x).flip.flip (b x) (a x) + relabel k f.series := by
    rw [whiskerLeft_def, tensorHom_series, id_eq_wires, map_add, relabel_relabel,
      relabel_relabel]
    congr 1
    simp only [wires, wireSeries, map_sum, relabel_signedWire, Sign.flip_flip]
    rfl
  have hrange : (Set.range Sum.inr : Set (((unit : Prog Series).ports ⊕ (X ⊗ Z).ports) ⊕
      (X ⊗ Y).ports)) = Set.range b ∪ Set.range fun t => k (j t) := by
    ext w
    constructor
    · rintro ⟨x | y, rfl⟩
      · exact .inl ⟨x, rfl⟩
      · refine .inr ⟨Sum.inr (p.toEquiv.symm y), ?_⟩
        show Sum.inr (Sum.inr (p.toEquiv (p.toEquiv.symm y))) = _
        rw [Equiv.apply_symm_apply]
    · rintro (⟨x, rfl⟩ | ⟨e | x, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact e.elim
      · exact ⟨_, rfl⟩
  apply relabel_injective (Embedding.inl : (unit : Prog Series).ports ⊕ (X ⊗ Z).ports ↪
    ((unit : Prog Series).ports ⊕ (X ⊗ Z).ports) ⊕ (X ⊗ Y).ports)
  rw [comp_def, relabel_inl_comp, compSeries, hA, hC, hrange, relabel_relabel]
  rw [show ∀ A B C : Series (((unit : Prog Series).ports ⊕ (X ⊗ Z).ports) ⊕ (X ⊗ Y).ports),
    A + (B + C) = A + (C + B) from fun A B C => by abel]
  exact hbend

end Prog

end Contraction.Logic

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory MonoidalClosed Function Contraction.Logic
open TranscendentalSyntax (Sign)

universe u

namespace InterfaceProg

open ExecutionRules

variable {Sym : Type u} {Ω : Type u} [Infinite Sym]

/-- **Currying a morphism into a point**: `curry (ρ ≫ f)`, the point of `R ⊸ S = R* ⊗ S` that
names `f : R ⟶ S`, is the cup of `R` followed by `R* ⊗ f`. It is Mathlib's
`tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft`, read through the currying of the closed
structure of the left duals. -/
theorem curry_rightUnitor_hom_comp {R S : InterfaceProg Sym} (f : R ⟶ S) :
    curry ((ρ_ R).hom ≫ f) = η_ R.dual R ≫ R.dual ◁ f := by
  rw [curry_eq]
  change (tensorLeftHomEquiv _ R.dual R _ (𝟙 _)) ≫ R.dual ◁ ((ρ_ R).hom ≫ f) = _
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- Read in Prog of the calculus, the cup of `R` followed by `R* ⊗ f` is the cup of the pairing
of `R*` with `R` followed by `R* ⊗ f`. -/
theorem εIso_comp_cup_whiskerLeft {R S : InterfaceProg Sym} (f : R ⟶ S) :
    εIso.hom ≫ (η_ R.dual R ≫ R.dual ◁ f).hom ≫ (μIso R.dual S).inv =
      (Prog.coevaluation (Prog.Pairing.ofDual (Interface.toProg R)) :
          𝟙_ (CalculusProg Sym) ⟶ toCalculus.obj R.dual ⊗ toCalculus.obj R) ≫
        toCalculus.obj R.dual ◁ f.hom := by
  have hη : (η_ R.dual R).hom = εIso.inv ≫
      (Prog.coevaluation (Prog.Pairing.ofDual (Interface.toProg R)) :
          𝟙_ (CalculusProg Sym) ⟶ toCalculus.obj R.dual ⊗ toCalculus.obj R) ≫
        (μIso R.dual R).hom :=
    toCalculus.map_preimage _
  change εIso.hom ≫ ((η_ R.dual R).hom ≫ ((μIso _ _).inv ≫ (toCalculus.obj R.dual ◁ f.hom) ≫
    (μIso _ _).hom)) ≫ (μIso R.dual S).inv = _
  rw [hη]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- **The point that names `f` has the series of `f`**: along placements of the symbols of `R`
and `S` in disjoint symbols, the cup of `R` followed by `R* ⊗ f`, a point of `R* ⊗ S`, has the
series of `f`. -/
theorem relabel_cup_whiskerLeft {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω)
    (j' : S.symbols ↪ Ω) (h : ∀ a b, j a ≠ j' b) (f : R ⟶ S) :
    relabel (pointAt (tensorAt (R := R.dual) j j' h)) (η_ R.dual R ≫ R.dual ◁ f).hom.series =
      relabel (sumElimEmbedding j j' h) f.hom.series := by
  calc _ = relabel (Prog.pointIn (Prog.tensorIn (P := toCalculus.obj R.dual)
          (P' := toCalculus.obj S) j j' h))
          (εIso.hom ≫ (η_ R.dual R ≫ R.dual ◁ f).hom ≫ (μIso R.dual S).inv).series :=
        (relabel_comp_μIso (R := R.dual) j j' h _).symm
    _ = relabel (Prog.pointIn (Prog.tensorIn (P := toCalculus.obj R.dual)
          (P' := toCalculus.obj S) j j' h))
          ((Prog.coevaluation (Prog.Pairing.ofDual (Interface.toProg R)) :
              𝟙_ (CalculusProg Sym) ⟶ toCalculus.obj R.dual ⊗ toCalculus.obj R) ≫
            toCalculus.obj R.dual ◁ f.hom).series :=
        relabel_series_of_eq (εIso_comp_cup_whiskerLeft f)
    _ = relabel (Prog.pointIn (Prog.tensorIn (P := toCalculus.obj R.dual)
          (P' := toCalculus.obj S) j j' h))
          (relabel (Prog.bendCup (Prog.Pairing.ofDual (Interface.toProg R)) (toCalculus.obj S))
            f.hom.series) :=
        congrArg _ (Prog.coevaluation_whiskerLeft_series _ f.hom)
    _ = _ := (relabel_relabel _ _ _).trans (relabel_congr (by rintro (a | b) <;> rfl) _)

end InterfaceProg

end Contraction.AtOne
