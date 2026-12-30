import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceEvaluations

/-!
# Currying in the paper's own `Prog`

Paper III (Logic) at main 2edd31c7, Proposition 4.10(1) and (2) (LOG-037) and Theorem 4.11(2)
(LOG-038), for the paper's own `Prog` (`InterfaceProg Sym`, the interfaces in an infinite set
`Sym` of symbols):

* the point `curry (ρ ≫ f)` of `R ⊸ S = R* ⊗ S` that names a morphism `f : R ⟶ S` is the cup of
  `R` followed by `R* ⊗ f` (`InterfaceProg.curry_rightUnitor_hom_comp`), and, read along
  placements of the symbols of `R` and `S` in disjoint symbols, it has the series of `f`
  (`InterfaceProg.relabel_cup_whiskerLeft`);
* for `g : S ⊗ R ⟶ Q`, `curry g : R ⟶ S* ⊗ Q` is the cup of `S` beside `R` followed by `S* ⊗ g`
  (`InterfaceProg.curry_eq_cup`), and, read along placements of the symbols of `R`, `S` and `Q`
  in disjoint symbols, it has the series of `g` (`InterfaceProg.relabel_curry`);
* the symmetry is made of wires, so that composing with it moves the placements
  (`InterfaceProg.relabel_braiding_hom_comp`), and currying the first factor,
  `InterfaceProg.curryRight f = curry (β ≫ f)` for `f : R ⊗ S ⟶ Q`, keeps the series of `f`
  (`InterfaceProg.relabel_curryRight`).

They come from two theorems for Prog over any model of the rules, by bending in the wire
calculus, as for the caps of `Lists/AtOne/Prog/InterfaceDuals.lean`: the cup of a pairing of `X`
with `Y`, followed by `X ⊗ f` for a morphism `f : Y ⟶ Z`, is `f` with each port of `Y` moved to
its partner in `X` (`Logic.Prog.coevaluation_whiskerLeft_series`), and so is the cup beside a
passive factor `W`, followed by `X ⊗ f` for `f : Y ⊗ W ⟶ Z` (`Logic.Prog.curry_series`); and
from the monoidal functor `InterfaceProg.toCalculus`, which carries the cup of `R` to the cup of
the pairing of `R*` with `R` through its unit and tensor maps, made of wires
(`InterfaceProg.εIso_comp_cup_whiskerLeft`, `InterfaceProg.curry_hom_comp_μIso_inv`).
`Lists/AtOne/Logic/ProgSlackTensor.lean` uses it for the points of the internal hom, and
`Lists/AtOne/Logic/ProgCurrying.lean` for currying.

Package declarations used: `Logic.Prog`, `Logic.Prog.Hom.liesOn`, `Logic.Prog.Hom.series`,
`Logic.Prog.Relabelling.toEquiv`, `Logic.Prog.compSeries`, `Logic.Prog.comp_def`,
`Logic.Prog.comp_wires_series`, `Logic.Prog.id_eq_wires`, `Logic.Prog.leftIn`, `Logic.Prog.ports`,
`Logic.Prog.relabel_inl_comp`, `Logic.Prog.rightIn`, `Logic.Prog.sign`, `Logic.Prog.wireSeries`,
`Logic.Prog.wires`, `Logic.Prog.wires_comp_series` (from `ExecutionRules/Category.lean`);
`Logic.Prog.Pairing`, `Logic.Prog.Pairing.ofDual`, `Logic.Prog.Pairing.sign_apply`,
`Logic.Prog.Pairing.toEquiv`, `Logic.Prog.coevaluation`, `Logic.Prog.coevaluation_series` (from
`ExecutionRules/Duality.lean`); `Logic.Prog.associator_hom_def`, `Logic.Prog.braiding_def`,
`Logic.Prog.leftUnitor_inv_def`, `Logic.Prog.tensorHom_series`, `Logic.Prog.unit`,
`Logic.Prog.whiskerLeft_def`, `Logic.Prog.whiskerRight_def`, `Logic.Prog.wiresIso_hom`,
`Logic.Prog.wiresIso_inv` (from `ExecutionRules/Monoidal.lean`); `Logic.ExecutionRules`,
`Logic.ExecutionRules.HasLiteral`, `Logic.ExecutionRules.relabel`,
`Logic.ExecutionRules.relabel_congr`, `Logic.ExecutionRules.relabel_injective`,
`Logic.ExecutionRules.relabel_relabel`, `Logic.ExecutionRules.relabel_signedWire`,
`Logic.ExecutionRules.wire`, `Logic.signedWire`, `Logic.signedWire_flip`, `Logic.sumElimEmbedding`
(from `ExecutionRules/Rules.lean`); `CalculusProg` (from `Lists/AtOne/Prog/Calculus.lean`);
`Logic.Prog.pointIn`, `Logic.Prog.tensorIn` (from `Lists/AtOne/Prog/Evaluations.lean`);
`InterfaceProg.pointAt`, `InterfaceProg.relabel_comp_μIso`, `InterfaceProg.relabel_series_of_eq`,
`InterfaceProg.tensorAt` (from `Lists/AtOne/Prog/InterfaceEvaluations.lean`); `Interface`,
`Interface.symbols`, `Interface.tensorRelabelling`, `Interface.toProg`, `InterfaceProg`,
`InterfaceProg.dual`, `InterfaceProg.toCalculus`, `InterfaceProg.εIso`, `InterfaceProg.μIso` (from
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

/-- The ports of `(Y ⊗ W) ⊕ Z` sent into `W ⊕ (X ⊗ Z)`: each port of `Y` to its partner in `X`,
those of `W` to the domain `W`, those of `Z` to the factor `Z`. -/
def bendCurry (p : Pairing X Y) (W Z : Prog Series) :
    (Y ⊗ W).ports ⊕ Z.ports ↪ W.ports ⊕ (X ⊗ Z).ports where
  toFun
    | Sum.inl (Sum.inl y) => Sum.inr (Sum.inl (p.toEquiv.symm y))
    | Sum.inl (Sum.inr w) => Sum.inl w
    | Sum.inr z => Sum.inr (Sum.inr z)
  inj' := by
    rintro ((y | w) | z) ((y' | w') | z') h
    · obtain rfl := p.toEquiv.symm.injective (Sum.inl_injective (Sum.inr_injective h))
      rfl
    · exact absurd h Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · obtain rfl := Sum.inl_injective h
      rfl
    · exact absurd h Sum.inl_ne_inr
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · exact absurd h Sum.inr_ne_inl
    · obtain rfl := Sum.inr_injective (Sum.inr_injective h)
      rfl

/-- **The cup of a pairing bends the domain beside a passive factor**. -/
theorem curry_series (p : Pairing X Y) {W Z : Prog Series} (f : Y ⊗ W ⟶ Z) :
    ((λ_ W).inv ≫ (coevaluation p : 𝟙_ (Prog Series) ⟶ X ⊗ Y) ▷ W ≫ (α_ X Y W).hom ≫
      X ◁ f).series = relabel (bendCurry p W Z) f.series := by
  let M : Prog Series := X ⊗ (Y ⊗ W)
  let k : (Y ⊗ W).ports ⊕ Z.ports ↪ (W.ports ⊕ (X ⊗ Z).ports) ⊕ M.ports :=
    (Embedding.sumMap Embedding.inr Embedding.inr).trans (rightIn W M (X ⊗ Z))
  let x : W.ports ↪ (W.ports ⊕ (X ⊗ Z).ports) ⊕ M.ports := Embedding.inl.trans Embedding.inl
  let a : X.ports ↪ (W.ports ⊕ (X ⊗ Z).ports) ⊕ M.ports :=
    ⟨fun t => Sum.inl (Sum.inr (Sum.inl t)), fun _ _ h =>
      Sum.inl_injective (Sum.inr_injective (Sum.inl_injective h))⟩
  let b : X.ports ↪ (W.ports ⊕ (X ⊗ Z).ports) ⊕ M.ports :=
    ⟨fun t => Sum.inr (Sum.inl t), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩
  let j : W.ports ⊕ X.ports ↪ (Y ⊗ W).ports ⊕ Z.ports :=
    sumElimEmbedding ((Embedding.inr : W.ports ↪ (Y ⊗ W).ports).trans Embedding.inl)
      (p.toEquiv.toEmbedding.trans ((Embedding.inl : Y.ports ↪ (Y ⊗ W).ports).trans
        Embedding.inl))
      fun _ _ h => Sum.inr_ne_inl (Sum.inl_injective h)
  have hj : ∀ t, j (Sum.inr t) = Sum.inl (Sum.inl (p.toEquiv t)) := fun _ => rfl
  have hs : ∀ t s', HasLiteral f.series (j t) s' →
      s' = (Sum.elim (fun t => W.sign t) (fun t => (X.sign t).flip) t).flip := by
    rintro (t | t) s' h
    · exact f.liesOn _ _ h
    · rw [Sum.elim_inr, ← p.sign_apply]
      rw [hj] at h
      exact f.liesOn _ _ h
  have hbend := execute_bend f.series (fun t => W.sign t) (fun t => (X.sign t).flip) j hs
    k x a b
    (by
      rintro ((y | w) | z) t h
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl (Sum.inl_injective h))
    (by
      rintro ((y | w) | z) t h
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl (Sum.inr_injective (Sum.inl_injective h)))
    (by
      rintro ((y | w) | z) t h
      · exact Sum.inr_ne_inl (Sum.inr_injective h)
      · exact Sum.inr_ne_inl (Sum.inr_injective h)
      · exact Sum.inl_ne_inr h)
    (fun _ _ h => Sum.inl_ne_inr (Sum.inl_injective h)) (fun _ _ h => Sum.inl_ne_inr h)
    (fun _ _ h => Sum.inl_ne_inr h)
    ((bendCurry p W Z).trans Embedding.inl) (fun _ => rfl)
    (fun t => by
      show Sum.inl (Sum.inr (Sum.inl (p.toEquiv.symm (p.toEquiv t)))) =
        Sum.inl (Sum.inr (Sum.inl t))
      rw [Equiv.symm_apply_apply])
    (by
      rintro ((y | t) | z) hy
      · refine absurd ⟨Sum.inr (p.toEquiv.symm y), ?_⟩ hy
        rw [hj, Equiv.apply_symm_apply]
      · exact absurd ⟨Sum.inl t, rfl⟩ hy
      · rfl)
  have hA : relabel (leftIn W M (X ⊗ Z)) ((λ_ W).inv ≫
      (coevaluation p : 𝟙_ (Prog Series) ⟶ X ⊗ Y) ▷ W ≫ (α_ X Y W).hom).series =
      ∑ t, signedWire wire (W.sign t) (x t) (k (j (Sum.inl t))) +
        ∑ t, signedWire wire (X.sign t).flip (b t) (k (j (Sum.inr t))) := by
    rw [leftUnitor_inv_def, wires_comp_series, associator_hom_def, comp_wires_series,
      whiskerRight_def, tensorHom_series, coevaluation_series, id_eq_wires, map_add, map_add,
      map_add, add_comm]
    congr 1
    · simp only [wires, wireSeries, map_sum, relabel_signedWire]
      rfl
    · simp only [map_sum, relabel_signedWire]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← signedWire_flip wire (X.sign t)]
      rfl
  have hC : relabel (rightIn W M (X ⊗ Z)) (X ◁ f).series =
      ∑ t, signedWire wire (X.sign t).flip.flip (b t) (a t) + relabel k f.series := by
    rw [whiskerLeft_def, tensorHom_series, id_eq_wires, map_add, relabel_relabel,
      relabel_relabel]
    congr 1
    simp only [wires, wireSeries, map_sum, relabel_signedWire, Sign.flip_flip]
    rfl
  have hrange : (Set.range Sum.inr : Set ((W.ports ⊕ (X ⊗ Z).ports) ⊕ M.ports)) =
      Set.range b ∪ Set.range fun t => k (j t) := by
    ext w
    constructor
    · rintro ⟨t | y | t, rfl⟩
      · exact .inl ⟨t, rfl⟩
      · refine .inr ⟨Sum.inr (p.toEquiv.symm y), ?_⟩
        show Sum.inr (Sum.inr (Sum.inl (p.toEquiv (p.toEquiv.symm y)))) = _
        rw [Equiv.apply_symm_apply]
      · exact .inr ⟨Sum.inl t, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t | t, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  apply relabel_injective (Embedding.inl : W.ports ⊕ (X ⊗ Z).ports ↪
    (W.ports ⊕ (X ⊗ Z).ports) ⊕ M.ports)
  rw [show (λ_ W).inv ≫ (coevaluation p : 𝟙_ (Prog Series) ⟶ X ⊗ Y) ▷ W ≫ (α_ X Y W).hom ≫
      X ◁ f = ((λ_ W).inv ≫ (coevaluation p : 𝟙_ (Prog Series) ⟶ X ⊗ Y) ▷ W ≫
        (α_ X Y W).hom) ≫ X ◁ f by simp only [Category.assoc]]
  rw [comp_def, relabel_inl_comp, compSeries, hA, hC, hrange, relabel_relabel]
  rw [show ∀ A B C D : Series ((W.ports ⊕ (X ⊗ Z).ports) ⊕ M.ports),
    A + B + (C + D) = A + B + (D + C) from fun A B C D => by abel]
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

/-! ## Currying a morphism `S ⊗ R ⟶ Q` -/

/-- **Currying in the paper's own `Prog`**: for `g : S ⊗ R ⟶ Q`, `curry g : R ⟶ S* ⊗ Q` is
`R ≅ I ⊗ R`, the cup of `S` beside `R`, the associator and `S* ⊗ g`. -/
theorem curry_eq_cup {R S Q : InterfaceProg Sym} (g : S ⊗ R ⟶ Q) :
    curry g = (λ_ R).inv ≫ η_ S.dual S ▷ R ≫ (α_ S.dual S R).hom ≫ S.dual ◁ g := by
  rw [curry_eq]
  change (tensorLeftHomEquiv _ S.dual S _ (𝟙 _)) ≫ S.dual ◁ g = _
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- Read in Prog of the calculus, `curry g` is the cup of the pairing of `S*` with `S` beside
`R`, followed by `S* ⊗ g` through the tensor map of `S ⊗ R`. -/
theorem curry_hom_comp_μIso_inv {R S Q : InterfaceProg Sym} (g : S ⊗ R ⟶ Q) :
    (curry g).hom ≫ (μIso S.dual Q).inv =
      (λ_ (toCalculus.obj R)).inv ≫
        (Prog.coevaluation (Prog.Pairing.ofDual (Interface.toProg S)) :
          𝟙_ (CalculusProg Sym) ⟶ toCalculus.obj S.dual ⊗ toCalculus.obj S) ▷
          toCalculus.obj R ≫
        (α_ (toCalculus.obj S.dual) (toCalculus.obj S) (toCalculus.obj R)).hom ≫
        toCalculus.obj S.dual ◁ ((μIso S R).hom ≫ g.hom) := by
  have hη : (η_ S.dual S).hom = εIso.inv ≫
      (Prog.coevaluation (Prog.Pairing.ofDual (Interface.toProg S)) :
          𝟙_ (CalculusProg Sym) ⟶ toCalculus.obj S.dual ⊗ toCalculus.obj S) ≫
        (μIso S.dual S).hom :=
    toCalculus.map_preimage _
  rw [curry_eq_cup]
  change (((λ_ (toCalculus.obj R)).inv ≫ εIso.hom ▷ toCalculus.obj R ≫
      (μIso (𝟙_ (InterfaceProg Sym)) R).hom) ≫
    (((μIso (𝟙_ (InterfaceProg Sym)) R).inv ≫ (η_ S.dual S).hom ▷ toCalculus.obj R ≫
      (μIso (S.dual ⊗ S) R).hom) ≫
    ((((μIso (S.dual ⊗ S) R).inv ≫ (μIso S.dual S).inv ▷ toCalculus.obj R) ≫
      (α_ (toCalculus.obj S.dual) (toCalculus.obj S) (toCalculus.obj R)).hom ≫
      toCalculus.obj S.dual ◁ (μIso S R).hom ≫ (μIso S.dual (S ⊗ R)).hom) ≫
    ((μIso S.dual (S ⊗ R)).inv ≫ toCalculus.obj S.dual ◁ g.hom ≫ (μIso S.dual Q).hom)))) ≫
    (μIso S.dual Q).inv = _
  rw [hη]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
    comp_whiskerRight, whiskerLeft_comp, hom_inv_whiskerRight_assoc]

/-- A placement disjoint from those of the symbols of `R` and `S` is disjoint from their
placement of the symbols of `R ⊗ S`. -/
theorem ne_tensorAt {R S : InterfaceProg Sym} {T : Type u} {i : T ↪ Ω} {j : R.symbols ↪ Ω}
    {j' : S.symbols ↪ Ω} (h : ∀ a b, j a ≠ j' b) (hj : ∀ t a, i t ≠ j a)
    (hj' : ∀ t b, i t ≠ j' b) (t : T) (c : (R ⊗ S).symbols) : i t ≠ tensorAt j j' h c := by
  change i t ≠ sumElimEmbedding j j' h ((Interface.tensorRelabelling R S).toEquiv c)
  generalize (Interface.tensorRelabelling R S).toEquiv c = y
  rcases y with a | b
  exacts [hj t a, hj' t b]

/-- The placement of the symbols of `R ⊗ S` covers those of `R` and `S`. -/
theorem range_tensorAt {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) : Set.range (tensorAt j j' h) = Set.range j ∪ Set.range j' := by
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    change sumElimEmbedding j j' h ((Interface.tensorRelabelling R S).toEquiv c) ∈ _
    generalize (Interface.tensorRelabelling R S).toEquiv c = y
    rcases y with a | b
    exacts [.inl ⟨a, rfl⟩, .inr ⟨b, rfl⟩]
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨(Interface.tensorRelabelling R S).toEquiv.symm (Sum.inl a), ?_⟩
      change sumElimEmbedding j j' h ((Interface.tensorRelabelling R S).toEquiv
        ((Interface.tensorRelabelling R S).toEquiv.symm (Sum.inl a))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    · refine ⟨(Interface.tensorRelabelling R S).toEquiv.symm (Sum.inr b), ?_⟩
      change sumElimEmbedding j j' h ((Interface.tensorRelabelling R S).toEquiv
        ((Interface.tensorRelabelling R S).toEquiv.symm (Sum.inr b))) = _
      rw [Equiv.apply_symm_apply]
      rfl

/-- The symbols of `R ⊗ S` and of `Q`, the ports of the morphisms `R ⊗ S ⟶ Q`, placed along
placements of the symbols of `R`, `S` and `Q` in disjoint symbols. -/
noncomputable abbrev fromTensorAt {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) :
    (R ⊗ S).symbols ⊕ Q.symbols ↪ Ω :=
  sumElimEmbedding (tensorAt jR jS hRS) jQ fun c b h =>
    ne_tensorAt hRS (fun t a h' => hRQ a t h'.symm) (fun t a h' => hSQ a t h'.symm) b c h.symm

/-- The symbols of `R` and of `S ⊗ Q`, the ports of the morphisms `R ⟶ S ⊗ Q`, placed along
placements of the symbols of `R`, `S` and `Q` in disjoint symbols. -/
noncomputable abbrev intoTensorAt {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) :
    R.symbols ⊕ (S ⊗ Q).symbols ↪ Ω :=
  sumElimEmbedding jR (tensorAt jS jQ hSQ) (ne_tensorAt hSQ hRS hRQ)

/-- A morphism into `S ⊗ Q` and the morphism into the tensor of Prog of the calculus that
`toCalculus` gives, after the wires of its tensor map, have the same series along placements in
disjoint symbols. -/
theorem relabel_hom_comp_μIso_inv {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) (f : R ⟶ S ⊗ Q) :
    relabel (sumElimEmbedding jR
        (Prog.tensorIn (P := toCalculus.obj S) (P' := toCalculus.obj Q) jS jQ hSQ)
        (by rintro a (b | c); exacts [hRS a b, hRQ a c]))
      (f.hom ≫ (μIso S Q).inv).series =
      relabel (intoTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series := by
  rw [μIso, Prog.wiresIso_inv, Prog.comp_wires_series]
  exact (relabel_relabel _ _ _).trans (relabel_congr (by rintro (a | b) <;> rfl) _)

/-- A morphism out of `R ⊗ S` and the morphism out of the tensor of Prog of the calculus that
`toCalculus` gives, before the wires of its tensor map, have the same series along placements in
disjoint symbols. -/
theorem relabel_μIso_hom_comp_hom {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) (f : R ⊗ S ⟶ Q) :
    relabel (sumElimEmbedding
        (Prog.tensorIn (P := toCalculus.obj R) (P' := toCalculus.obj S) jR jS hRS) jQ
        (by rintro (a | b) c; exacts [hRQ a c, hSQ b c]))
      ((μIso R S).hom ≫ f.hom).series =
      relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series := by
  rw [μIso, Prog.wiresIso_hom, Prog.wires_comp_series]
  exact (relabel_relabel _ _ _).trans (relabel_congr (by rintro (a | b) <;> rfl) _)

/-- **Currying keeps the series**: for `g : S ⊗ R ⟶ Q`, the morphism `curry g : R ⟶ S* ⊗ Q`
has the series of `g`, along placements of the symbols of `R`, `S` and `Q` in disjoint
symbols. -/
theorem relabel_curry {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω) (jS : S.symbols ↪ Ω)
    (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b) (hRQ : ∀ a b, jR a ≠ jQ b)
    (hSQ : ∀ a b, jS a ≠ jQ b) (g : S ⊗ R ⟶ Q) :
    relabel (intoTensorAt (S := S.dual) jR jS jQ hRS hRQ hSQ) (curry g).hom.series =
      relabel (fromTensorAt jS jR jQ (fun a b h => hRS b a h.symm) hSQ hRQ) g.hom.series :=
  calc _ = relabel (sumElimEmbedding jR
          (Prog.tensorIn (P := toCalculus.obj S.dual) (P' := toCalculus.obj Q) jS jQ hSQ)
          (by rintro a (b | c); exacts [hRS a b, hRQ a c]))
          ((curry g).hom ≫ (μIso S.dual Q).inv).series :=
        (relabel_hom_comp_μIso_inv (S := S.dual) jR jS jQ hRS hRQ hSQ (curry g)).symm
    _ = relabel (sumElimEmbedding jR
          (Prog.tensorIn (P := toCalculus.obj S.dual) (P' := toCalculus.obj Q) jS jQ hSQ)
          (by rintro a (b | c); exacts [hRS a b, hRQ a c]))
          (relabel (Prog.bendCurry (Prog.Pairing.ofDual (Interface.toProg S))
            (toCalculus.obj R) (toCalculus.obj Q)) ((μIso S R).hom ≫ g.hom).series) :=
        (relabel_series_of_eq (curry_hom_comp_μIso_inv g)).trans
          (congrArg _ (Prog.curry_series _ _))
    _ = relabel (sumElimEmbedding
          (Prog.tensorIn (P := toCalculus.obj S) (P' := toCalculus.obj R) jS jR
            fun a b h => hRS b a h.symm) jQ
          (by rintro (a | b) c; exacts [hSQ a c, hRQ b c]))
          ((μIso S R).hom ≫ g.hom).series :=
        (relabel_relabel _ _ _).trans (relabel_congr (by rintro ((a | b) | c) <;> rfl) _)
    _ = _ := relabel_μIso_hom_comp_hom jS jR jQ (fun a b h => hRS b a h.symm) hSQ hRQ g

/-- **The symmetry before a morphism exchanges the placements of the two factors**: the
symmetry of the paper's own `Prog` is made of wires. -/
theorem relabel_braiding_hom_comp {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) (f : R ⊗ S ⟶ Q) :
    relabel (fromTensorAt jS jR jQ (fun a b h => hRS b a h.symm) hSQ hRQ)
        ((β_ S R).hom ≫ f).hom.series =
      relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series := by
  have hβ : (β_ S R).hom.hom = (μIso S R).inv ≫
      (β_ (toCalculus.obj S) (toCalculus.obj R)).hom ≫ (μIso R S).hom :=
    toCalculus.map_preimage _
  have e : (μIso S R).hom ≫ ((β_ S R).hom ≫ f).hom =
      (β_ (toCalculus.obj S) (toCalculus.obj R)).hom ≫ (μIso R S).hom ≫ f.hom := by
    change (μIso S R).hom ≫ ((β_ S R).hom.hom ≫ f.hom) = _
    rw [hβ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  calc _ = relabel (sumElimEmbedding
          (Prog.tensorIn (P := toCalculus.obj S) (P' := toCalculus.obj R) jS jR
            fun a b h => hRS b a h.symm) jQ
          (by rintro (a | b) c; exacts [hSQ a c, hRQ b c]))
          ((μIso S R).hom ≫ ((β_ S R).hom ≫ f).hom).series :=
        (relabel_μIso_hom_comp_hom jS jR jQ (fun a b h => hRS b a h.symm) hSQ hRQ _).symm
    _ = relabel (sumElimEmbedding
          (Prog.tensorIn (P := toCalculus.obj S) (P' := toCalculus.obj R) jS jR
            fun a b h => hRS b a h.symm) jQ
          (by rintro (a | b) c; exacts [hSQ a c, hRQ b c]))
          ((β_ (toCalculus.obj S) (toCalculus.obj R)).hom ≫ (μIso R S).hom ≫ f.hom).series :=
        relabel_series_of_eq e
    _ = relabel (sumElimEmbedding
          (Prog.tensorIn (P := toCalculus.obj R) (P' := toCalculus.obj S) jR jS hRS) jQ
          (by rintro (a | b) c; exacts [hRQ a c, hSQ b c]))
          ((μIso R S).hom ≫ f.hom).series := by
        rw [Prog.braiding_def, Prog.wiresIso_hom, Prog.wires_comp_series]
        exact (relabel_relabel _ _ _).trans
          (relabel_congr (by rintro ((a | b) | c) <;> rfl) _)
    _ = _ := relabel_μIso_hom_comp_hom jR jS jQ hRS hRQ hSQ f

/-- **Currying the first factor**, Paper III's: a morphism `f : R ⊗ S ⟶ Q` and the morphism
`R ⟶ S* ⊗ Q`, the curried composite of the symmetry `S ⊗ R ⟶ R ⊗ S` and `f`. -/
noncomputable def curryRight {R S Q : InterfaceProg Sym} : (R ⊗ S ⟶ Q) ≃ (R ⟶ S.dual ⊗ Q) where
  toFun f := curry ((β_ S R).hom ≫ f)
  invFun g := (β_ S R).inv ≫ uncurry g
  left_inv f := by simp only [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc]
  right_inv g := by
    simp only [Iso.hom_inv_id_assoc]
    exact MonoidalClosed.curry_uncurry g

/-- **Currying the first factor keeps the series** (Paper III at main 2edd31c7, Proposition
4.10(2), LOG-037): along placements of the symbols of `R`, `S` and `Q` in disjoint symbols,
`curryRight f : R ⟶ S* ⊗ Q` has the series of `f : R ⊗ S ⟶ Q`. -/
theorem relabel_curryRight {R S Q : InterfaceProg Sym} (jR : R.symbols ↪ Ω)
    (jS : S.symbols ↪ Ω) (jQ : Q.symbols ↪ Ω) (hRS : ∀ a b, jR a ≠ jS b)
    (hRQ : ∀ a b, jR a ≠ jQ b) (hSQ : ∀ a b, jS a ≠ jQ b) (f : R ⊗ S ⟶ Q) :
    relabel (intoTensorAt (S := S.dual) jR jS jQ hRS hRQ hSQ) (curryRight f).hom.series =
      relabel (fromTensorAt jR jS jQ hRS hRQ hSQ) f.hom.series :=
  (relabel_curry jR jS jQ hRS hRQ hSQ ((β_ S R).hom ≫ f)).trans
    (relabel_braiding_hom_comp jR jS jQ hRS hRQ hSQ f)

end InterfaceProg

end Contraction.AtOne
