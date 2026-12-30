import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceScalars
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Trace

/-!
# Points and tests of the dual interface

Paper III (Logic) at main 0e8f3800, the paragraph after Definition 4.1 (LOG-028): a morphism
`f : R → S` is also a morphism `S* → R*`, the same series. For the unit `I = ∅` this says that a
test `x : R → I` of `R` is a point `I → R*` of `R*`, and that a point `u : I → R` of `R` is a test
`R* → I` of `R*`, with the same series. This module gives the morphism `S* → R*` and the two
bijections for the paper's own `Prog` (`InterfaceProg`, `Lists/AtOne/Prog/Interfaces.lean`) and
shows that they are those of its compact closed structure, through the cap `R ⊗ R* → I`.

* `Prog.rightUnitor_inv_whiskerLeft_evaluation_series`, for `Prog` over any model of the rules:
  for a pairing of `X` with `Y` and a point `v` of `X`, the composite `Y ≅ Y ⊗ I → Y ⊗ X → I` of
  `v` and the cap of the pairing is `v` with each port of `X` moved to its partner in `Y`. The
  wires of the identity of `Y` and of the cap compose to wires, and the identity law relabels
  (`ExecutionRules.execute_bend`). `Prog.braiding_evaluation_ofDual`: the cap of `R ⊗ R*` read
  through the symmetry is the cap of the pairing of `R` with `R*`.
* `Prog.whiskerLeft_evaluation_series` and `Prog.whiskerRight_evaluation_series`, in the same way:
  the cap of a pairing after a morphism moves each port of its codomain, or of its domain, to its
  partner. `Prog.transpose f : S* → R*`, the series of `f : R → S` with its two sides exchanged;
  `Prog.whiskerLeft_transpose_evaluation`: `R ⊗ S* → R ⊗ R* → I`, the cap of `R` after the
  transpose, is `R ⊗ S* → S ⊗ S* → I`, the cap of `S` after `f`.
* `InterfaceProg.testPoint R : (R ⟶ I) ≃ (I ⟶ R*)` and
  `InterfaceProg.pointTest R : (I ⟶ R) ≃ (R* ⟶ I)`: the same series, as both sides lie on `R*`,
  and on `R = R**` (`InterfaceProg.toSym_testPoint`, `InterfaceProg.toSym_pointTest`). The
  outcome of a point `u` against a test `x` is that of the point `x` of `R*` against the test `u`
  (`InterfaceProg.testPoint_comp_pointTest`).
* `InterfaceProg.cap_testPoint`: `R ≅ R ⊗ I → R ⊗ R* → I`, the cap after the point of `R*` that a
  test `x` of `R` names, is `x`; `InterfaceProg.cap_point`: `R* ≅ I ⊗ R* → R ⊗ R* → I`, the cap
  after a point `u` of `R`, is the test `pointTest R u` of `R*`. Read in `Sym`:
  `InterfaceProg.toSym_capPoint` and `InterfaceProg.toSym_capTest`.
* `InterfaceProg.transpose`: a morphism `f : R → S` of the paper's `Prog` as the morphism
  `f : S* → R*`, the same series read in `Sym` (`InterfaceProg.toSym_transpose`, and
  `InterfaceProg.homEquiv_transpose` for interfaces with no common symbol); `f** = f` on
  `R** = R` (`InterfaceProg.transpose_transpose`, `InterfaceProg.dual_dual`), as an identity
  between two interfaces with the same symbols keeps series
  (`InterfaceProg.eqToHom_comp_hom_series`, `InterfaceProg.comp_eqToHom_hom_series`). It is
  the dual of the compact closed structure: `InterfaceProg.whiskerLeft_transpose_cap`, and
  Mathlib's left adjoint mate (`InterfaceProg.transpose_eq_leftAdjointMate`).

It uses, of this package, `Prog`, `Prog.Pairing`, `Prog.evaluation`, `Prog.wires`,
`Prog.compSeries`, `ExecutionRules.execute_bend`, of Mathlib, `CategoryTheory.leftAdjointMate`
and `CategoryTheory.tensorLeftHomEquiv`, and of `Lists/AtOne/Prog/`, `InterfaceProg`,
`InterfaceProg.homEquiv`, `InterfaceProg.toSym_comp`, `InterfaceProg.scalarEquiv`, the monoidal
structure of `InterfaceProg` and `Interface.signed_eq_empty`.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Function
open TranscendentalSyntax (Sign)

universe u v

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {X Y : Prog Series}

open ExecutionRules

/-- The ports of `I ⊕ X` sent into `Y ⊕ I`, each port of `X` to its partner in `Y`. -/
def bendPoint (p : Pairing X Y) :
    (unit : Prog Series).ports ⊕ X.ports ↪ Y.ports ⊕ (unit : Prog Series).ports where
  toFun
    | Sum.inl a => isEmptyElim a
    | Sum.inr x => Sum.inl (p.toEquiv x)
  inj' := by
    rintro (a | x) (b | y) h
    · exact isEmptyElim a
    · exact isEmptyElim a
    · exact isEmptyElim b
    · exact congrArg Sum.inr (p.toEquiv.injective (Sum.inl_injective h))

/-- The ports of `I ⊕ X` placed in `Y ⊕ (Y ⊗ X)`, those of `X` on the factor `X`. -/
def placePoint (X Y : Prog Series) :
    (unit : Prog Series).ports ⊕ X.ports ↪ Y.ports ⊕ (Y ⊗ X).ports where
  toFun
    | Sum.inl a => isEmptyElim a
    | Sum.inr x => Sum.inr (Sum.inr x)
  inj' := by
    rintro (a | x) (b | y) h
    · exact isEmptyElim a
    · exact isEmptyElim a
    · exact isEmptyElim b
    · cases h; rfl

/-- `Y ≅ Y ⊗ I → Y ⊗ X` for a point `v` of `X`: the wires of `Y` beside `v`. -/
theorem rightUnitor_inv_whiskerLeft_series (v : (unit : Prog Series) ⟶ X) :
    ((ρ_ Y).inv ≫ Y ◁ v).series =
      (∑ y, signedWire wire (Y.sign y) (Sum.inl y) (Sum.inr (Sum.inl y)) :
        Series (Y.ports ⊕ (Y ⊗ X).ports)) + relabel (placePoint X Y) v.series := by
  rw [rightUnitor_inv_def, wires_comp_series, whiskerLeft_def, tensorHom_series, id_eq_wires]
  simp only [wires, wireSeries, map_add, map_sum, relabel_signedWire, relabel_relabel]
  congr 1
  refine relabel_congr (fun z => ?_) _
  rcases z with a | x
  · exact PEmpty.elim a
  · rfl

/-- **The cap of a pairing bends a point**: for a pairing of `X` with `Y` and a point `v` of `X`,
`Y ≅ Y ⊗ I → Y ⊗ X → I` is `v` with each port of `X` moved to its partner in `Y`. -/
theorem rightUnitor_inv_whiskerLeft_evaluation_series (p : Pairing X Y)
    (v : (unit : Prog Series) ⟶ X) :
    ((ρ_ Y).inv ≫ Y ◁ v ≫ evaluation p).series = relabel (bendPoint p) v.series := by
  let k : (unit : Prog Series).ports ⊕ X.ports ↪
      (Y.ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports :=
    (placePoint X Y).trans (leftIn Y (Y ⊗ X) unit)
  let a : X.ports ↪ (Y.ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports :=
    ⟨fun x => Sum.inl (Sum.inl (p.toEquiv x)), fun _ _ h =>
      p.toEquiv.injective (Sum.inl_injective (Sum.inl_injective h))⟩
  let b : X.ports ↪ (Y.ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports :=
    ⟨fun x => Sum.inr (Sum.inl (p.toEquiv x)), fun _ _ h =>
      p.toEquiv.injective (Sum.inl_injective (Sum.inr_injective h))⟩
  let j : PEmpty ⊕ X.ports ↪ (unit : Prog Series).ports ⊕ X.ports := Embedding.refl _
  have hs : ∀ t s', HasLiteral v.series (j t) s' →
      s' = (Sum.elim (fun e : PEmpty => e.elim) (fun x => (X.sign x).flip) t).flip := by
    rintro (e | x) s' h
    · exact e.elim
    · rw [Sum.elim_inr, Sign.flip_flip]
      exact v.liesOn _ _ h
  have hbend := execute_bend v.series (fun e : PEmpty => e.elim) (fun x => (X.sign x).flip) j hs
    k Embedding.ofIsEmpty a b
    (fun _ t => t.elim)
    (by rintro (e | y) t h; exacts [e.elim, Sum.inr_ne_inl h])
    (by rintro (e | y) t h; exacts [e.elim, Sum.inr_ne_inl (Sum.inr_injective h)])
    (fun e => e.elim) (fun e => e.elim) (fun _ _ h => by cases h)
    ((bendPoint p).trans Embedding.inl) (fun e => e.elim) (fun _ => rfl)
    (fun y hy => absurd ⟨y, rfl⟩ hy)
  simp only [Fintype.sum_empty, zero_add] at hbend
  apply relabel_injective (Embedding.inl : Y.ports ⊕ (unit : Prog Series).ports ↪
    (Y.ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports)
  rw [← Category.assoc, comp_def, relabel_inl_comp, compSeries,
    rightUnitor_inv_whiskerLeft_series, evaluation_series, relabel_relabel]
  simp only [map_add, map_sum, relabel_signedWire, relabel_relabel]
  have hrange : (Set.range Sum.inr : Set ((Y.ports ⊕ (unit : Prog Series).ports) ⊕
      (Y ⊗ X).ports)) = Set.range b ∪ Set.range fun t => k (j t) := by
    ext z
    constructor
    · rintro ⟨y | x, rfl⟩
      · refine .inl ⟨p.toEquiv.symm y, ?_⟩
        show Sum.inr (Sum.inl (p.toEquiv (p.toEquiv.symm y))) = _
        rw [Equiv.apply_symm_apply]
      · exact .inr ⟨Sum.inr x, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨e | x, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact e.elim
      · exact ⟨_, rfl⟩
  have hA : (∑ y, signedWire wire (Y.sign y) (leftIn Y (Y ⊗ X) unit (Sum.inl y))
        (leftIn Y (Y ⊗ X) unit (Sum.inr (Sum.inl y))) :
          Series ((Y.ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports)) =
      ∑ x, signedWire wire (X.sign x).flip.flip (b x) (a x) := by
    rw [← p.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [p.sign_apply, Sign.flip_flip, ← signedWire_flip wire (X.sign x)]
    rfl
  have hC : (∑ x, signedWire wire (X.sign x)
        (rightIn Y (Y ⊗ X) unit (Sum.inl (Sum.inr x)))
        (rightIn Y (Y ⊗ X) unit (Sum.inl (Sum.inl (p.toEquiv x)))) :
          Series ((Y.ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports)) =
      ∑ x, signedWire wire (X.sign x).flip (b x) (k (j (Sum.inr x))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [signedWire_flip]
    rfl
  rw [hrange, hA, hC]
  rw [show ∀ A B C : Series ((Y.ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports),
    (A + B) + C = C + (B + A) from fun A B C => by abel]
  exact hbend

/-- The cap of `R* ⊗ R` read through the symmetry is the cap of the pairing of `R` with `R*`. -/
theorem braiding_evaluation_ofDual (R : Prog Series) :
    (β_ (dual R) R).hom ≫ evaluation (Pairing.ofDual R) = evaluation (Pairing.toDual R) := by
  ext1
  rw [braiding_def, wiresIso_hom, wires_comp_series, evaluation_series, evaluation_series]
  simp only [map_sum, relabel_signedWire]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact signedWire_flip wire (R.sign a) _ _

/-- The ports of `Z ⊕ X` sent into `(Y ⊗ Z) ⊕ I`: those of `Z` to the factor `Z`, each port of
`X` to its partner in `Y`. -/
def bendTarget (p : Pairing X Y) (Z : Prog Series) :
    Z.ports ⊕ X.ports ↪ (Y ⊗ Z).ports ⊕ (unit : Prog Series).ports where
  toFun
    | Sum.inl z => Sum.inl (Sum.inr z)
    | Sum.inr x => Sum.inl (Sum.inl (p.toEquiv x))
  inj' := by
    rintro (z | x) (z' | x') h
    · exact congrArg Sum.inl (Sum.inr_injective (Sum.inl_injective h))
    · exact absurd (Sum.inl_injective h) Sum.inr_ne_inl
    · exact absurd (Sum.inl_injective h) Sum.inl_ne_inr
    · exact congrArg Sum.inr (p.toEquiv.injective (Sum.inl_injective (Sum.inl_injective h)))

/-- The ports of `Z ⊕ Y` sent into `(Z ⊗ X) ⊕ I`: those of `Z` to the factor `Z`, each port of
`Y` to its partner in `X`. -/
def bendSource (p : Pairing X Y) (Z : Prog Series) :
    Z.ports ⊕ Y.ports ↪ (Z ⊗ X).ports ⊕ (unit : Prog Series).ports where
  toFun
    | Sum.inl z => Sum.inl (Sum.inl z)
    | Sum.inr y => Sum.inl (Sum.inr (p.toEquiv.symm y))
  inj' := by
    rintro (z | y) (z' | y') h
    · exact congrArg Sum.inl (Sum.inl_injective (Sum.inl_injective h))
    · exact absurd (Sum.inl_injective h) Sum.inl_ne_inr
    · exact absurd (Sum.inl_injective h) Sum.inr_ne_inl
    · exact congrArg Sum.inr
        (p.toEquiv.symm.injective (Sum.inr_injective (Sum.inl_injective h)))

/-- **The cap of a pairing bends the codomain**: for a pairing of `X` with `Y` and a morphism
`g : Z → X`, the composite `Y ⊗ Z → Y ⊗ X → I` of `g` and the cap of the pairing is `g` with
each port of `X` moved to its partner in `Y`. -/
theorem whiskerLeft_evaluation_series (p : Pairing X Y) {Z : Prog Series} (g : Z ⟶ X) :
    (Y ◁ g ≫ evaluation p).series = relabel (bendTarget p Z) g.series := by
  let k : Z.ports ⊕ X.ports ↪ ((Y ⊗ Z).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports :=
    (Embedding.sumMap Embedding.inr Embedding.inr).trans (leftIn (Y ⊗ Z) (Y ⊗ X) unit)
  let a : X.ports ↪ ((Y ⊗ Z).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports :=
    ⟨fun x => Sum.inl (Sum.inl (Sum.inl (p.toEquiv x))), fun _ _ h =>
      p.toEquiv.injective (Sum.inl_injective (Sum.inl_injective (Sum.inl_injective h)))⟩
  let b : X.ports ↪ ((Y ⊗ Z).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports :=
    ⟨fun x => Sum.inr (Sum.inl (p.toEquiv x)), fun _ _ h =>
      p.toEquiv.injective (Sum.inl_injective (Sum.inr_injective h))⟩
  let j : PEmpty ⊕ X.ports ↪ Z.ports ⊕ X.ports :=
    Embedding.sumMap Embedding.ofIsEmpty (Embedding.refl _)
  have hs : ∀ t s', HasLiteral g.series (j t) s' →
      s' = (Sum.elim (fun e : PEmpty => e.elim) (fun x => (X.sign x).flip) t).flip := by
    rintro (e | x) s' h
    · exact e.elim
    · rw [Sum.elim_inr, Sign.flip_flip]
      exact g.liesOn _ _ h
  have hbend := execute_bend g.series (fun e : PEmpty => e.elim) (fun x => (X.sign x).flip) j hs
    k Embedding.ofIsEmpty a b
    (fun _ t => t.elim)
    (by
      rintro (z | x) t h
      · exact Sum.inr_ne_inl (Sum.inl_injective (Sum.inl_injective h))
      · exact Sum.inr_ne_inl h)
    (by
      rintro (z | x) t h
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl (Sum.inr_injective h))
    (fun e => e.elim) (fun e => e.elim) (fun _ _ h => by cases h)
    ((bendTarget p Z).trans Embedding.inl) (fun e => e.elim) (fun _ => rfl)
    (by
      rintro (z | x) hy
      · rfl
      · exact absurd ⟨Sum.inr x, rfl⟩ hy)
  simp only [Fintype.sum_empty, zero_add] at hbend
  apply relabel_injective (Embedding.inl : (Y ⊗ Z).ports ⊕ (unit : Prog Series).ports ↪
    ((Y ⊗ Z).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports)
  rw [comp_def, relabel_inl_comp, compSeries, whiskerLeft_def, tensorHom_series, id_eq_wires,
    evaluation_series, relabel_relabel]
  simp only [wires, wireSeries, map_add, map_sum, relabel_signedWire, relabel_relabel]
  have hrange : (Set.range Sum.inr : Set (((Y ⊗ Z).ports ⊕ (unit : Prog Series).ports) ⊕
      (Y ⊗ X).ports)) = Set.range b ∪ Set.range fun t => k (j t) := by
    ext w
    constructor
    · rintro ⟨y | x, rfl⟩
      · refine .inl ⟨p.toEquiv.symm y, ?_⟩
        show Sum.inr (Sum.inl (p.toEquiv (p.toEquiv.symm y))) = _
        rw [Equiv.apply_symm_apply]
      · exact .inr ⟨Sum.inr x, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨e | x, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact e.elim
      · exact ⟨_, rfl⟩
  have hA : (∑ y, signedWire wire (Y.sign y)
        (leftIn (Y ⊗ Z) (Y ⊗ X) unit ((Embedding.inl.sumMap Embedding.inl) (Sum.inl y)))
        (leftIn (Y ⊗ Z) (Y ⊗ X) unit
          ((Embedding.inl.sumMap Embedding.inl) (Sum.inr ((Relabelling.refl Y).toEquiv y)))) :
          Series (((Y ⊗ Z).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports)) =
      ∑ x, signedWire wire (X.sign x).flip.flip (b x) (a x) := by
    rw [← p.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [p.sign_apply, Sign.flip_flip, ← signedWire_flip wire (X.sign x)]
    rfl
  have hC : (∑ x, signedWire wire (X.sign x) (rightIn (Y ⊗ Z) (Y ⊗ X) unit (Sum.inl (Sum.inr x)))
        (rightIn (Y ⊗ Z) (Y ⊗ X) unit (Sum.inl (Sum.inl (p.toEquiv x)))) :
          Series (((Y ⊗ Z).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports)) =
      ∑ x, signedWire wire (X.sign x).flip (b x) (k (j (Sum.inr x))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [signedWire_flip]
    rfl
  rw [hrange, hA, hC]
  rw [show ∀ A B C : Series (((Y ⊗ Z).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports),
    (A + B) + C = C + (B + A) from fun A B C => by abel]
  exact hbend

/-- **The cap of a pairing bends the domain**: for a pairing of `X` with `Y` and a morphism
`f : Z → Y`, the composite `Z ⊗ X → Y ⊗ X → I` of `f` and the cap of the pairing is `f` with
each port of `Y` moved to its partner in `X`. -/
theorem whiskerRight_evaluation_series (p : Pairing X Y) {Z : Prog Series} (f : Z ⟶ Y) :
    (f ▷ X ≫ evaluation p).series = relabel (bendSource p Z) f.series := by
  let k : Z.ports ⊕ Y.ports ↪ ((Z ⊗ X).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports :=
    (Embedding.sumMap Embedding.inl Embedding.inl).trans (leftIn (Z ⊗ X) (Y ⊗ X) unit)
  let a : Y.ports ↪ ((Z ⊗ X).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports :=
    ⟨fun y => Sum.inl (Sum.inl (Sum.inr (p.toEquiv.symm y))), fun _ _ h =>
      p.toEquiv.symm.injective (Sum.inr_injective (Sum.inl_injective (Sum.inl_injective h)))⟩
  let b : Y.ports ↪ ((Z ⊗ X).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports :=
    ⟨fun y => Sum.inr (Sum.inr (p.toEquiv.symm y)), fun _ _ h =>
      p.toEquiv.symm.injective (Sum.inr_injective (Sum.inr_injective h))⟩
  let j : PEmpty ⊕ Y.ports ↪ Z.ports ⊕ Y.ports :=
    Embedding.sumMap Embedding.ofIsEmpty (Embedding.refl _)
  have hs : ∀ t s', HasLiteral f.series (j t) s' →
      s' = (Sum.elim (fun e : PEmpty => e.elim) (fun y => (Y.sign y).flip) t).flip := by
    rintro (e | y) s' h
    · exact e.elim
    · rw [Sum.elim_inr, Sign.flip_flip]
      exact f.liesOn _ _ h
  have hbend := execute_bend f.series (fun e : PEmpty => e.elim) (fun y => (Y.sign y).flip) j hs
    k Embedding.ofIsEmpty a b
    (fun _ t => t.elim)
    (by
      rintro (z | y) t h
      · exact Sum.inl_ne_inr (Sum.inl_injective (Sum.inl_injective h))
      · exact Sum.inr_ne_inl h)
    (by
      rintro (z | y) t h
      · exact Sum.inl_ne_inr h
      · exact Sum.inl_ne_inr (Sum.inr_injective h))
    (fun e => e.elim) (fun e => e.elim) (fun _ _ h => by cases h)
    ((bendSource p Z).trans Embedding.inl) (fun e => e.elim) (fun _ => rfl)
    (by
      rintro (z | y) hy
      · rfl
      · exact absurd ⟨Sum.inr y, rfl⟩ hy)
  simp only [Fintype.sum_empty, zero_add] at hbend
  apply relabel_injective (Embedding.inl : (Z ⊗ X).ports ⊕ (unit : Prog Series).ports ↪
    ((Z ⊗ X).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports)
  rw [comp_def, relabel_inl_comp, compSeries, whiskerRight_def, tensorHom_series, id_eq_wires,
    evaluation_series, relabel_relabel]
  simp only [wires, wireSeries, map_add, map_sum, relabel_signedWire, relabel_relabel]
  have hrange : (Set.range Sum.inr : Set (((Z ⊗ X).ports ⊕ (unit : Prog Series).ports) ⊕
      (Y ⊗ X).ports)) = Set.range b ∪ Set.range fun t => k (j t) := by
    ext w
    constructor
    · rintro ⟨y | x, rfl⟩
      · exact .inr ⟨Sum.inr y, rfl⟩
      · refine .inl ⟨p.toEquiv x, ?_⟩
        show Sum.inr (Sum.inr (p.toEquiv.symm (p.toEquiv x))) = _
        rw [Equiv.symm_apply_apply]
    · rintro (⟨y, rfl⟩ | ⟨e | y, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact e.elim
      · exact ⟨_, rfl⟩
  have hA : (∑ x, signedWire wire (X.sign x)
        (leftIn (Z ⊗ X) (Y ⊗ X) unit ((Embedding.inr.sumMap Embedding.inr) (Sum.inl x)))
        (leftIn (Z ⊗ X) (Y ⊗ X) unit
          ((Embedding.inr.sumMap Embedding.inr) (Sum.inr ((Relabelling.refl X).toEquiv x)))) :
          Series (((Z ⊗ X).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports)) =
      ∑ y, signedWire wire (Y.sign y).flip.flip (b y) (a y) := by
    rw [← p.toEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Sign.flip_flip, p.sign_eq_flip, signedWire_flip]
    rfl
  have hC : (∑ x, signedWire wire (X.sign x) (rightIn (Z ⊗ X) (Y ⊗ X) unit (Sum.inl (Sum.inr x)))
        (rightIn (Z ⊗ X) (Y ⊗ X) unit (Sum.inl (Sum.inl (p.toEquiv x)))) :
          Series (((Z ⊗ X).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports)) =
      ∑ y, signedWire wire (Y.sign y).flip (b y) (k (j (Sum.inr y))) := by
    rw [← p.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [p.sign_apply, Sign.flip_flip]
    show _ = signedWire wire (X.sign x) (Sum.inr (Sum.inr (p.toEquiv.symm (p.toEquiv x))))
      (Sum.inr (Sum.inl (p.toEquiv x)))
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hrange, hA, hC]
  rw [show ∀ A B C : Series (((Z ⊗ X).ports ⊕ (unit : Prog Series).ports) ⊕ (Y ⊗ X).ports),
    (A + B) + C = C + (A + B) from fun A B C => add_comm _ _]
  exact hbend

variable {R S : Prog Series}

/-- The ports of `R ⊕ S` as those of `S* ⊕ R*`: the two sides exchanged. -/
def transposePorts (R S : Prog Series) : R.ports ⊕ S.ports ↪ (dual S).ports ⊕ (dual R).ports :=
  (Equiv.sumComm R.ports S.ports).toEmbedding

/-- **A morphism `f : R → S` is a morphism `S* → R*`, the same series** (Paper III at main
0e8f3800, the paragraph after Definition 4.1), with its two sides exchanged. -/
def transpose (f : R ⟶ S) : dual S ⟶ dual R where
  series := relabel (transposePorts R S) f.series
  liesOn := f.liesOn.relabel fun z => by
    rcases z with a | b
    · rfl
    · exact Sign.flip_flip (S.sign b)

theorem transpose_series (f : R ⟶ S) :
    (transpose f).series = relabel (transposePorts R S) f.series :=
  rfl

/-- **The transpose is the dual of the compact closed structure**: `R ⊗ S* → R ⊗ R* → I`, the cap
of `R` after the transpose of `f`, is `R ⊗ S* → S ⊗ S* → I`, the cap of `S` after `f`. -/
@[reassoc]
theorem whiskerLeft_transpose_evaluation (f : R ⟶ S) :
    R ◁ transpose f ≫ evaluation (Pairing.ofDual R) =
      f ▷ dual S ≫ evaluation (Pairing.ofDual S) := by
  ext1
  rw [whiskerLeft_evaluation_series, whiskerRight_evaluation_series, transpose_series,
    relabel_relabel]
  refine relabel_congr (fun z => ?_) _
  rcases z with r | s <;> rfl

end Prog

end Contraction.Logic

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory Function Contraction.Logic
open TranscendentalSyntax (Sign)

universe u

variable {Sym : Type u}

/-- `R** = R` on signed symbols. -/
theorem Interface.signed_dual_dual (R : Interface Sym) : R.dual.dual.signed = R.signed := by
  ext ⟨s, a⟩
  exact exists_congr fun h => by
    show s = (R.sign ⟨a, h⟩).flip.flip ↔ s = R.sign ⟨a, h⟩
    rw [TranscendentalSyntax.Sign.flip_flip]

/-- `R** = R`. -/
theorem Interface.dual_dual (R : Interface Sym) : R.dual.dual = R := by
  rcases R with ⟨symbols, sign⟩
  show Interface.mk symbols (fun a => (sign a).flip.flip) = Interface.mk symbols sign
  congr 1
  funext a
  exact TranscendentalSyntax.Sign.flip_flip _

namespace InterfaceProg

private theorem signed_test (R : InterfaceProg Sym) :
    R.dual.signed ∪ (empty : InterfaceProg Sym).signed =
      (empty : InterfaceProg Sym).dual.signed ∪ R.dual.signed := by
  rw [Interface.signed_eq_empty (T := Interface.empty) rfl,
    Interface.signed_eq_empty (T := Interface.dual Interface.empty) rfl, Set.union_empty,
    Set.empty_union]

private theorem signed_point (R : InterfaceProg Sym) :
    (empty : InterfaceProg Sym).dual.signed ∪ R.signed =
      R.dual.dual.signed ∪ (empty : InterfaceProg Sym).signed := by
  rw [Interface.signed_eq_empty (T := Interface.empty) rfl,
    Interface.signed_eq_empty (T := Interface.dual Interface.empty) rfl, Set.union_empty,
    Set.empty_union, Interface.signed_dual_dual]

/-- **A test of `R` is a point of `R*`, the same series** (Paper III at main 0e8f3800, the
paragraph after Definition 4.1): both are the series that lie on `R*`. -/
noncomputable def testPoint (R : InterfaceProg Sym) :
    (R ⟶ empty) ≃ ((empty : InterfaceProg Sym) ⟶ R.dual) :=
  (homEquiv R empty (Interface.disjoint_empty_right _)).trans
    ((Equiv.subtypeEquivProp (by rw [signed_test])).trans
      (homEquiv empty R.dual (Interface.disjoint_empty_left _)).symm)

/-- **A point of `R` is a test of `R*`, the same series**: both are the series that lie on
`R = R**`. -/
noncomputable def pointTest (R : InterfaceProg Sym) :
    ((empty : InterfaceProg Sym) ⟶ R) ≃ (R.dual ⟶ empty) :=
  (homEquiv empty R (Interface.disjoint_empty_left _)).trans
    ((Equiv.subtypeEquivProp (by rw [signed_point])).trans
      (homEquiv R.dual empty (Interface.disjoint_empty_right _)).symm)

/-- The point `testPoint R x` of `R*`, read in `Sym`, is the test `x`. -/
theorem toSym_testPoint (R : InterfaceProg Sym) (x : R ⟶ empty) :
    toSym (Interface.place empty R.dual (Interface.disjoint_empty_left _)) (testPoint R x) =
      toSym (R.place empty (Interface.disjoint_empty_right _)) x := by
  show (homEquiv empty R.dual _ (testPoint R x)).1 = (homEquiv R empty _ x).1
  rw [testPoint, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The test `pointTest R u` of `R*`, read in `Sym`, is the point `u`. -/
theorem toSym_pointTest (R : InterfaceProg Sym) (u : empty ⟶ R) :
    toSym (R.dual.place empty (Interface.disjoint_empty_right _)) (pointTest R u) =
      toSym (Interface.place empty R (Interface.disjoint_empty_left _)) u := by
  show (homEquiv R.dual empty _ (pointTest R u)).1 = (homEquiv empty R _ u).1
  rw [pointTest, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The outcome of a point `u` of `R` against a test `x` is that of the point `x` of `R*` against
the test `u`: both execute `R` on `u + x`. -/
theorem testPoint_comp_pointTest (R : InterfaceProg Sym) (x : R ⟶ empty)
    (u : empty ⟶ R) : testPoint R x ≫ pointTest R u = u ≫ x := by
  classical
  refine scalarEquiv.injective (Subtype.ext ?_)
  rw [scalarEquiv_apply, scalarEquiv_apply,
    toSym_comp (Interface.disjoint_empty_left _) disjoint_empty_empty
      (Interface.disjoint_empty_right _),
    toSym_comp (Interface.disjoint_empty_left _) disjoint_empty_empty
      (Interface.disjoint_empty_right _),
    toSym_testPoint, toSym_pointTest, add_comm]
  rfl

/-! ## A morphism `R → S` is a morphism `S* → R*` -/

/-- **A morphism `f : R → S` of Paper III's `Prog` is a morphism `S* → R*`, the same series**
(Paper III at main 0e8f3800, the paragraph after Definition 4.1). -/
noncomputable def transpose {R S : InterfaceProg Sym} (f : R ⟶ S) : S.dual ⟶ R.dual :=
  InducedCategory.homMk (Prog.transpose f.hom)

theorem transpose_hom {R S : InterfaceProg Sym} (f : R ⟶ S) :
    (transpose f).hom = Prog.transpose f.hom :=
  rfl

/-- The transpose of `f`, read in `Sym` with its sides exchanged, is `f`. -/
theorem toSym_transpose {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : R ⟶ S) :
    toSym (R := S.dual) (S := R.dual) ((Equiv.sumComm S.symbols R.symbols).toEmbedding.trans i)
      (transpose f) = toSym i f := by
  unfold toSym CalculusProg.toSym
  congr 1
  exact (ExecutionRules.relabel_relabel _ _ _).trans
    (ExecutionRules.relabel_congr (by rintro (a | b) <;> rfl) _)

/-- **For interfaces with no common symbol, `f : R → S` and `f : S* → R*` are the same series**
(Paper III at main 0e8f3800, the paragraph after Definition 4.1), read in `Sym`. -/
theorem homEquiv_transpose {R S : InterfaceProg Sym} (h : Disjoint R.symbols S.symbols)
    (f : R ⟶ S) :
    (homEquiv S.dual R.dual h.symm (transpose f)).1 = (homEquiv R S h f).1 :=
  (CalculusProg.toSym_congr (by rintro (a | b) <;> rfl) (transpose f).hom).trans
    (toSym_transpose (R.place S h) f)

/-- `R** = R`, in Paper III's `Prog`. -/
theorem dual_dual (R : InterfaceProg Sym) : (R.dual.dual : InterfaceProg Sym) = R :=
  Interface.dual_dual R

/-- The identity between two interfaces with the same symbols keeps the series of a
morphism out of the second. -/
theorem eqToHom_comp_hom_series {T : Finset Sym} {s s' : T → Sign} (hs : s = s')
    (h : @Eq (InterfaceProg Sym) (⟨T, s⟩ : Interface Sym) (⟨T, s'⟩ : Interface Sym))
    {S : InterfaceProg Sym}
    (g : @Quiver.Hom (InterfaceProg Sym) _ (⟨T, s'⟩ : Interface Sym) S) :
    (eqToHom h ≫ g).hom.series = g.hom.series := by
  subst hs
  rw [eqToHom_refl, Category.id_comp]

/-- The identity between two interfaces with the same symbols keeps the series of a
morphism into the first. -/
theorem comp_eqToHom_hom_series {T : Finset Sym} {s s' : T → Sign} (hs : s = s')
    (h : @Eq (InterfaceProg Sym) (⟨T, s⟩ : Interface Sym) (⟨T, s'⟩ : Interface Sym))
    {R : InterfaceProg Sym}
    (g : @Quiver.Hom (InterfaceProg Sym) _ R (⟨T, s⟩ : Interface Sym)) :
    (g ≫ eqToHom h).hom.series = g.hom.series := by
  subst hs
  rw [eqToHom_refl, Category.comp_id]

/-- **`f** = f`** (Paper III at main 0e8f3800, the paragraph after Definition 4.1): the transpose
of the transpose of `f` is `f`, on `R** = R` and `S** = S`. -/
theorem transpose_transpose {R S : InterfaceProg Sym} (f : R ⟶ S) :
    eqToHom (dual_dual R).symm ≫ transpose (transpose f) = f ≫ eqToHom (dual_dual S).symm := by
  apply InducedCategory.hom_ext
  apply Prog.hom_ext
  refine (eqToHom_comp_hom_series (T := R.symbols) (s := R.sign)
    (s' := fun a => (R.sign a).flip.flip) (funext fun a => (Sign.flip_flip _).symm)
    (dual_dual R).symm _).trans (Eq.trans ?_ (comp_eqToHom_hom_series (T := S.symbols)
      (s := S.sign) (s' := fun a => (S.sign a).flip.flip)
      (funext fun a => (Sign.flip_flip _).symm) (dual_dual S).symm f).symm)
  exact (ExecutionRules.relabel_relabel _ _ _).trans
    ((ExecutionRules.relabel_congr (by rintro (a | b) <;> rfl) _).trans
      (ExecutionRules.relabel_refl _))

variable [Infinite Sym]

/-- **The cap turns a point of `R*` into the test of `R` with the same series**:
`R ≅ R ⊗ I → R ⊗ R* → I`, for a point `p` of `R*`, read in `Sym`, is `p`. -/
theorem toSym_capPoint (R : InterfaceProg Sym) (p : (empty : InterfaceProg Sym) ⟶ R.dual) :
    toSym (R.place empty (Interface.disjoint_empty_right _))
        ((ρ_ R).inv ≫ R ◁ p ≫ ε_ R.dual R) =
      toSym (Interface.place empty R.dual (Interface.disjoint_empty_left _)) p := by
  have hε : (ε_ R.dual R).hom = (μIso R R.dual).inv ≫
      Prog.evaluation (Prog.Pairing.ofDual (Interface.toProg R)) ≫ εIso.hom :=
    toCalculus.map_preimage _
  have hρ : (ρ_ R).inv.hom = (ρ_ (toCalculus.obj R)).inv ≫ (toCalculus.obj R ◁ εIso.hom) ≫
      (μIso R empty).hom := rfl
  have hw : (R ◁ p).hom = (μIso R empty).inv ≫ (toCalculus.obj R ◁ p.hom) ≫
      (μIso R R.dual).hom := rfl
  have h : ((ρ_ R).inv ≫ R ◁ p ≫ ε_ R.dual R).hom =
      ((ρ_ (Interface.toProg R)).inv ≫ Interface.toProg R ◁
          (Prog.wires Interface.emptyRelabelling ≫ p.hom :
            (Prog.unit : CalculusProg Sym) ⟶ Prog.dual (Interface.toProg R)) ≫
        Prog.evaluation (Prog.Pairing.ofDual (Interface.toProg R))) ≫
        Prog.wires Interface.emptyRelabelling := by
    simp only [InducedCategory.comp_hom, hρ, hw, hε, Category.assoc, Iso.hom_inv_id_assoc]
    erw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl
  unfold toSym
  refine (congrArg (CalculusProg.toSym _) h).trans ?_
  refine (CalculusProg.toSym_comp_wires _ _ _).trans ?_
  unfold CalculusProg.toSym
  refine congrArg sortSeries.symm ?_
  refine (congrArg (ExecutionRules.relabel _)
    ((Prog.rightUnitor_inv_whiskerLeft_evaluation_series _ _).trans
      (congrArg (ExecutionRules.relabel _) (Prog.wires_comp_series _ _)))).trans ?_
  refine (congrArg (ExecutionRules.relabel _) (ExecutionRules.relabel_relabel _ _ _)).trans ?_
  refine (ExecutionRules.relabel_relabel _ _ _).trans ?_
  refine ExecutionRules.relabel_congr (fun z => ?_) _
  rcases z with a | a
  · exact (Finset.notMem_empty _ a.2).elim
  · rfl

/-- **The cap turns a point of `R` into the test of `R*` with the same series**:
`R* ≅ I ⊗ R* → R ⊗ R* → I`, for a point `u` of `R`, read in `Sym`, is `u`. -/
theorem toSym_capTest (R : InterfaceProg Sym) (u : (empty : InterfaceProg Sym) ⟶ R) :
    toSym (R.dual.place empty (Interface.disjoint_empty_right _))
        ((λ_ R.dual).inv ≫ u ▷ R.dual ≫ ε_ R.dual R) =
      toSym (Interface.place empty R (Interface.disjoint_empty_left _)) u := by
  have e : (λ_ R.dual).inv ≫ u ▷ R.dual ≫ ε_ R.dual R =
      (ρ_ R.dual).inv ≫ R.dual ◁ u ≫ (β_ R.dual R).hom ≫ ε_ R.dual R := by
    rw [BraidedCategory.braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc]
  rw [e]
  have hε : (ε_ R.dual R).hom = (μIso R R.dual).inv ≫
      Prog.evaluation (Prog.Pairing.ofDual (Interface.toProg R)) ≫ εIso.hom :=
    toCalculus.map_preimage _
  have hβ : (β_ R.dual R).hom.hom = (μIso R.dual R).inv ≫
      (β_ (toCalculus.obj R.dual) (toCalculus.obj R)).hom ≫ (μIso R R.dual).hom :=
    toCalculus.map_preimage _
  have hρ : (ρ_ R.dual).inv.hom = (ρ_ (toCalculus.obj R.dual)).inv ≫
      (toCalculus.obj R.dual ◁ εIso.hom) ≫ (μIso R.dual empty).hom := rfl
  have hw : (R.dual ◁ u).hom = (μIso R.dual empty).inv ≫ (toCalculus.obj R.dual ◁ u.hom) ≫
      (μIso R.dual R).hom := rfl
  have hb : (β_ (toCalculus.obj R.dual) (toCalculus.obj R)).hom ≫
      Prog.evaluation (Prog.Pairing.ofDual (Interface.toProg R)) =
        Prog.evaluation (Prog.Pairing.toDual (Interface.toProg R)) :=
    Prog.braiding_evaluation_ofDual _
  have h : ((ρ_ R.dual).inv ≫ R.dual ◁ u ≫ (β_ R.dual R).hom ≫ ε_ R.dual R).hom =
      ((ρ_ (Prog.dual (Interface.toProg R))).inv ≫ Prog.dual (Interface.toProg R) ◁
          (Prog.wires Interface.emptyRelabelling ≫ u.hom :
            (Prog.unit : CalculusProg Sym) ⟶ Interface.toProg R) ≫
        Prog.evaluation (Prog.Pairing.toDual (Interface.toProg R))) ≫
        Prog.wires Interface.emptyRelabelling := by
    simp only [InducedCategory.comp_hom, hρ, hw, hβ, hε, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hb]
    erw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl
  unfold toSym
  refine (congrArg (CalculusProg.toSym _) h).trans ?_
  refine (CalculusProg.toSym_comp_wires _ _ _).trans ?_
  unfold CalculusProg.toSym
  refine congrArg sortSeries.symm ?_
  refine (congrArg (ExecutionRules.relabel _)
    ((Prog.rightUnitor_inv_whiskerLeft_evaluation_series _ _).trans
      (congrArg (ExecutionRules.relabel _) (Prog.wires_comp_series _ _)))).trans ?_
  refine (congrArg (ExecutionRules.relabel _) (ExecutionRules.relabel_relabel _ _ _)).trans ?_
  refine (ExecutionRules.relabel_relabel _ _ _).trans ?_
  refine ExecutionRules.relabel_congr (fun z => ?_) _
  rcases z with a | a
  · exact (Finset.notMem_empty _ a.2).elim
  · rfl

/-- **The cap gives back a test from the point of `R*` that names it**:
`R ≅ R ⊗ I → R ⊗ R* → I`, after the point `testPoint R x` of `R*`, is `x`. -/
theorem cap_testPoint (R : InterfaceProg Sym) (x : R ⟶ empty) :
    (ρ_ R).inv ≫ R ◁ testPoint R x ≫ ε_ R.dual R = x :=
  (homEquiv R empty (Interface.disjoint_empty_right _)).injective (Subtype.ext
    ((toSym_capPoint R (testPoint R x)).trans (toSym_testPoint R x)))

/-- **The cap turns a point of `R` into the test of `R*` with the same series**:
`R* ≅ I ⊗ R* → R ⊗ R* → I`, after a point `u` of `R`, is `pointTest R u`. -/
theorem cap_point (R : InterfaceProg Sym) (u : (empty : InterfaceProg Sym) ⟶ R) :
    (λ_ R.dual).inv ≫ u ▷ R.dual ≫ ε_ R.dual R = pointTest R u :=
  (homEquiv R.dual empty (Interface.disjoint_empty_right _)).injective (Subtype.ext
    ((toSym_capTest R u).trans (toSym_pointTest R u).symm))

/-- **The cap after the transpose**: `R ⊗ S* → R ⊗ R* → I` is `R ⊗ S* → S ⊗ S* → I`. -/
theorem whiskerLeft_transpose_cap {R S : InterfaceProg Sym} (f : R ⟶ S) :
    R ◁ transpose f ≫ ε_ R.dual R = f ▷ S.dual ≫ ε_ S.dual S := by
  have hR : (ε_ R.dual R).hom = (μIso R R.dual).inv ≫
      Prog.evaluation (Prog.Pairing.ofDual (Interface.toProg R)) ≫ εIso.hom :=
    toCalculus.map_preimage _
  have hS : (ε_ S.dual S).hom = (μIso S S.dual).inv ≫
      Prog.evaluation (Prog.Pairing.ofDual (Interface.toProg S)) ≫ εIso.hom :=
    toCalculus.map_preimage _
  apply InducedCategory.hom_ext
  rw [InducedCategory.comp_hom, InducedCategory.comp_hom, hR, hS]
  change ((μIso R S.dual).inv ≫ (toCalculus.obj R ◁ (transpose f).hom) ≫
      (μIso R R.dual).hom) ≫ _ =
    ((μIso R S.dual).inv ≫ (f.hom ▷ toCalculus.obj S.dual) ≫ (μIso S S.dual).hom) ≫ _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  congr 1
  exact Prog.whiskerLeft_transpose_evaluation_assoc f.hom εIso.hom

/-- **The transpose is the dual of compact closure**: Paper III's `f : S* → R*` is Mathlib's left
adjoint mate of `f` for the duals of `Prog`. -/
theorem transpose_eq_leftAdjointMate {R S : InterfaceProg Sym} (f : R ⟶ S) :
    transpose f = (ᘁf) := by
  apply (cancel_mono (ρ_ (ᘁR)).inv).1
  rw [← tensorLeftHomEquiv_whiskerLeft_comp_evaluation,
    ← tensorLeftHomEquiv_whiskerRight_comp_evaluation]
  exact congrArg _ (whiskerLeft_transpose_cap f)

end InterfaceProg

end Contraction.AtOne
