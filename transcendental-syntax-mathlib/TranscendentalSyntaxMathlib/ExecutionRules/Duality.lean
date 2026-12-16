import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TranscendentalSyntaxMathlib.ExecutionRules.Monoidal

/-!
# Prog is compact closed

Paper III (Logic) at 964c2c6a, the step *Duality* of the proof of Theorem 2.8 (LOG-008), over any
family of series with the rules of `ExecutionRules` (`TranscendentalSyntaxMathlib/ExecutionRules/Rules.lean`), for
the symmetric monoidal category `Prog` of `TranscendentalSyntaxMathlib/ExecutionRules/Monoidal.lean`.

**Duals.** The dual `R*` of an interface has its ports with the opposite signs (`Prog.dual`). A
pairing of `X` with `Y` (`Prog.Pairing`) is a bijection of their ports that flips signs. Its unit
`I → X ⊗ Y` (`Prog.coevaluation`) and its counit `Y ⊗ X → I` (`Prog.evaluation`) are the wires
between partners. For the pairing of `R*` with `R` they are Paper III's `cup_R : I → R* ⊗ R` and
`cap_R : R ⊗ R* → I`, which are the wires of `id_R` (`Prog.coevaluation_ofDual_series`,
`Prog.evaluation_ofDual_series`).

**Zigzags.** In both composites of the zigzag identities the copies form paths of four wires.
Staging (X2) executes the three middle copies one at a time, independent parts (X3) leaves alone
the wires that do not reach the copy being executed, and each stage composes a wire with a wire
(`ExecutionRules.execute_wires_path`). What is left is the wires of the identity
(`Prog.coevaluation_evaluation`, `Prog.evaluation_coevaluation`), as in the paper.

So every interface `R` has `R*` as its right dual and as its left dual: the instances
`ExactPairing R R*`, `ExactPairing R* R` and `RigidCategory (Prog Series)`. Mathlib has no class
of compact closed categories; a symmetric monoidal category in which every object has a dual is
one, so with `SymmetricCategory (Prog Series)` this is Theorem 2.8, its clause on scalars aside.

It uses the core's `TranscendentalSyntax.Sign.flip` and `TranscendentalSyntax.Sign.flip_flip`.
-/

namespace Contraction.Logic

open TranscendentalSyntax (Sign)
open Function (Embedding)
open CategoryTheory ExecutionRules
open scoped MonoidalCategory

universe u v

namespace ExecutionRules

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {α : Type u}

/-- A sum of wires has no literal on a set that none of their ends is in. -/
theorem noLiteralOn_sum_signedWire {T : Type*} [Fintype T] (s : T → Sign) (a b : T → α)
    {R : Set α} (ha : ∀ t, a t ∉ R) (hb : ∀ t, b t ∉ R) :
    NoLiteralOn (∑ t, signedWire wire (s t) (a t) (b t) : Series α) R :=
  NoLiteralOn.sum _ fun t _ c hc s' h => by
    rcases hasLiteral_signedWire h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ha t hc
    · exact hb t hc

/-- **Paths of wires.** For five injections `a`, `b`, `c`, `d` and `e` of `T` with disjoint ranges,
executing the copies `b`, `c` and `d` on the wires from `a` to `b`, from `c` to `d`, from `b` to `c`
and from `d` to `e`, all of the signs `s`, leaves the wires from `a` to `e`. Staging (X2) executes
the three copies one at a time, independent parts (X3) leaves alone the wires that do not reach
the copy being executed, and each stage composes a wire with a wire (`execute_wires_add_wires`):
the step *Duality* of the proof of Theorem 2.8 (LOG-008). -/
theorem execute_wires_path {T Ω : Type u} [Fintype T] (s : T → Sign) (a b c d e : T ↪ Ω)
    (hab : ∀ t t', a t ≠ b t') (hac : ∀ t t', a t ≠ c t') (had : ∀ t t', a t ≠ d t')
    (hae : ∀ t t', a t ≠ e t') (hbc : ∀ t t', b t ≠ c t') (hbd : ∀ t t', b t ≠ d t')
    (hbe : ∀ t t', b t ≠ e t') (hcd : ∀ t t', c t ≠ d t') (hce : ∀ t t', c t ≠ e t')
    (hde : ∀ t t', d t ≠ e t') :
    execute (Set.range b ∪ Set.range c ∪ Set.range d)
        (((∑ t, signedWire wire (s t) (a t) (b t) : Series Ω) +
            ∑ t, signedWire wire (s t) (c t) (d t)) +
          ((∑ t, signedWire wire (s t) (b t) (c t)) + ∑ t, signedWire wire (s t) (d t) (e t))) =
      ∑ t, signedWire wire (s t) (a t) (e t) := by
  have hBD : NoLiteralOn ((∑ t, signedWire wire (s t) (c t) (d t) : Series Ω) +
      ∑ t, signedWire wire (s t) (d t) (e t)) (Set.range b) :=
    (noLiteralOn_sum_signedWire (R := Set.range b) s c d (fun t ⟨t', h⟩ => hbc t' t h)
      (fun t ⟨t', h⟩ => hbd t' t h)).add
      (noLiteralOn_sum_signedWire (R := Set.range b) s d e (fun t ⟨t', h⟩ => hbd t' t h)
        (fun t ⟨t', h⟩ => hbe t' t h))
  have hD : NoLiteralOn (∑ t, signedWire wire (s t) (d t) (e t) : Series Ω) (Set.range c) :=
    noLiteralOn_sum_signedWire (R := Set.range c) s d e (fun t ⟨t', h⟩ => hcd t' t h)
      (fun t ⟨t', h⟩ => hce t' t h)
  rw [← execute_execute, ← execute_execute, add_add_add_comm,
    execute_add_of_noLiteralOn' _ _ hBD, execute_wires_add_wires s a b c hab hac hbc, ← add_assoc,
    execute_add_of_noLiteralOn' _ _ hD, execute_wires_add_wires s a c d hac had hcd,
    execute_wires_add_wires s a d e had hae hde]

end ExecutionRules

namespace Prog

variable {Series : Type u → Type v}

/-- The dual `R*` of an interface: the same ports with the opposite signs (Definition 2.7,
LOG-007). -/
def dual (R : Prog Series) : Prog Series := ⟨R.ports, fun a => (R.sign a).flip⟩

/-- A pairing of `X` with `Y`: a bijection of their ports that flips signs, as between `R` and
`R*`. -/
structure Pairing (X Y : Prog Series) where
  /-- The bijection of ports. -/
  toEquiv : X.ports ≃ Y.ports
  /-- Partners have opposite signs. -/
  sign_apply : ∀ a, Y.sign (toEquiv a) = (X.sign a).flip

namespace Pairing

variable {X Y : Prog Series}

/-- The sign of a port of `Y` is the opposite of its partner's. -/
theorem sign_eq_flip (p : Pairing X Y) (b : Y.ports) :
    Y.sign b = (X.sign (p.toEquiv.symm b)).flip := by
  rw [← p.sign_apply, Equiv.apply_symm_apply]

/-- `R` is paired with `R*`. -/
def toDual (R : Prog Series) : Pairing R (dual R) := ⟨Equiv.refl _, fun _ => rfl⟩

/-- `R*` is paired with `R`. -/
def ofDual (R : Prog Series) : Pairing (dual R) R :=
  ⟨Equiv.refl _, fun a => (Sign.flip_flip (R.sign a)).symm⟩

end Pairing

variable [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {X Y : Prog Series}

/-- The unit `I → X ⊗ Y` of a pairing: for each port `a` of `X`, the wire of the sign of `a` from
its partner in `Y` to `a`. -/
def coevaluation (p : Pairing X Y) : unit ⟶ tensorObj X Y where
  series := ∑ a, signedWire wire (X.sign a) (Sum.inr (Sum.inr (p.toEquiv a))) (Sum.inr (Sum.inl a))
  liesOn := LiesOn.sum _ fun a _ => liesOn_signedWire (p.sign_apply a) rfl

/-- The counit `Y ⊗ X → I` of a pairing: for each port `a` of `X`, the wire of the sign of `a`
from `a` to its partner in `Y`. -/
def evaluation (p : Pairing X Y) : tensorObj Y X ⟶ unit where
  series := ∑ a, signedWire wire (X.sign a) (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl (p.toEquiv a)))
  liesOn := LiesOn.sum _ fun a _ => liesOn_signedWire rfl (by
    show (Y.sign (p.toEquiv a)).flip = X.sign a
    rw [p.sign_apply, Sign.flip_flip])

theorem coevaluation_series (p : Pairing X Y) : (coevaluation p).series =
    ∑ a, signedWire wire (X.sign a) (Sum.inr (Sum.inr (p.toEquiv a))) (Sum.inr (Sum.inl a)) := rfl

theorem evaluation_series (p : Pairing X Y) : (evaluation p).series =
    ∑ a, signedWire wire (X.sign a) (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl (p.toEquiv a))) := rfl

theorem wires_series {R S : Prog Series} (e : Relabelling R S) :
    (wires e).series = ∑ a, signedWire wire (R.sign a) (Sum.inl a) (Sum.inr (e.toEquiv a)) := rfl

/-- **The first zigzag identity**, `(ε ⊗ Y) ∘ α⁻¹ ∘ (Y ⊗ η) = λ⁻¹ ∘ ρ`, by paths of wires. -/
theorem coevaluation_evaluation (p : Pairing X Y) :
    (tensorHom (𝟙 Y) (coevaluation p) ≫
        (wires (Relabelling.assoc Y X Y).symm :
          tensorObj Y (tensorObj X Y) ⟶ tensorObj (tensorObj Y X) Y)) ≫
        tensorHom (evaluation p) (𝟙 Y) =
      (wires (Relabelling.rightUnit Y) : tensorObj Y unit ⟶ Y) ≫
        (wires (Relabelling.leftUnit Y).symm : Y ⟶ tensorObj unit Y) := by
  rw [wires_comp_wires]
  ext1
  let iR : (tensorObj Y unit).ports ↪ ((Y.ports ⊕ PEmpty) ⊕ (PEmpty ⊕ Y.ports)) ⊕
      ((Y.ports ⊕ X.ports) ⊕ Y.ports) := Embedding.inl.trans Embedding.inl
  let iQ : (tensorObj unit Y).ports ↪ ((Y.ports ⊕ PEmpty) ⊕ (PEmpty ⊕ Y.ports)) ⊕
      ((Y.ports ⊕ X.ports) ⊕ Y.ports) := Embedding.inr.trans Embedding.inl
  let iS : (tensorObj (tensorObj Y X) Y).ports ↪ ((Y.ports ⊕ PEmpty) ⊕ (PEmpty ⊕ Y.ports)) ⊕
      ((Y.ports ⊕ X.ports) ⊕ Y.ports) := Embedding.inr
  have hRS : ∀ a b, iR a ≠ iS b := fun _ _ h => by cases h
  have hRQ : ∀ a b, iR a ≠ iQ b := fun _ _ h => by cases h
  have hSQ : ∀ a b, iS a ≠ iQ b := fun _ _ h => by cases h
  apply relabel_injective (sumElimEmbedding iR iQ hRQ)
  rw [comp_def, relabel_comp iR iS iQ hRS hRQ hSQ, comp_wires_series]
  simp only [tensorHom_series, id_eq_wires, wires_series, coevaluation_series, evaluation_series,
    map_add, map_sum, relabel_signedWire, Fintype.sum_sum_type, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  let s : Y.ports ↪ _ := Embedding.inl.trans iR
  let t : Y.ports ↪ _ := Embedding.inr.trans iQ
  let m₁ : Y.ports ↪ _ := (Embedding.inl.trans Embedding.inl).trans iS
  let mx : X.ports ↪ _ := (Embedding.inr.trans Embedding.inl).trans iS
  let m₂ : Y.ports ↪ _ := Embedding.inr.trans iS
  let mx' : Y.ports ↪ _ := p.toEquiv.symm.toEmbedding.trans mx
  show execute (Set.range iS)
      ((∑ y, signedWire wire (Y.sign y) (s y) (m₁ y) +
          ∑ a, signedWire wire (X.sign a) (m₂ (p.toEquiv a)) (mx a)) +
        (∑ a, signedWire wire (X.sign a) (mx a) (m₁ (p.toEquiv a)) +
          ∑ y, signedWire wire (Y.sign y) (m₂ y) (t y))) =
      ∑ y, signedWire wire (Y.sign y) (s y) (t y)
  have hB : (∑ a, signedWire wire (X.sign a) (m₂ (p.toEquiv a)) (mx a) : Series _) =
      ∑ y, signedWire wire (Y.sign y) (mx' y) (m₂ y) := by
    rw [← p.toEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.apply_symm_apply, p.sign_eq_flip y, signedWire_flip]
    rfl
  have hC : (∑ a, signedWire wire (X.sign a) (mx a) (m₁ (p.toEquiv a)) : Series _) =
      ∑ y, signedWire wire (Y.sign y) (m₁ y) (mx' y) := by
    rw [← p.toEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.apply_symm_apply, p.sign_eq_flip y, signedWire_flip]
    rfl
  have hrange : Set.range iS = Set.range m₁ ∪ Set.range mx' ∪ Set.range m₂ := by
    ext x
    constructor
    · rintro ⟨(y | a) | y, rfl⟩
      · exact .inl (.inl ⟨y, rfl⟩)
      · refine .inl (.inr ⟨p.toEquiv a, ?_⟩)
        simp only [mx', Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
        rfl
      · exact .inr ⟨y, rfl⟩
    · rintro ((⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩)
      · exact ⟨Sum.inl (Sum.inl y), rfl⟩
      · exact ⟨Sum.inl (Sum.inr (p.toEquiv.symm y)), rfl⟩
      · exact ⟨Sum.inr y, rfl⟩
  rw [hB, hC, hrange]
  exact execute_wires_path Y.sign s m₁ mx' m₂ t (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-- **The second zigzag identity**, `(X ⊗ ε) ∘ α ∘ (η ⊗ X) = ρ⁻¹ ∘ λ`, by paths of wires. -/
theorem evaluation_coevaluation (p : Pairing X Y) :
    (tensorHom (coevaluation p) (𝟙 X) ≫
        (wires (Relabelling.assoc X Y X) :
          tensorObj (tensorObj X Y) X ⟶ tensorObj X (tensorObj Y X))) ≫
        tensorHom (𝟙 X) (evaluation p) =
      (wires (Relabelling.leftUnit X) : tensorObj unit X ⟶ X) ≫
        (wires (Relabelling.rightUnit X).symm : X ⟶ tensorObj X unit) := by
  rw [wires_comp_wires]
  ext1
  let iR : (tensorObj unit X).ports ↪ ((PEmpty ⊕ X.ports) ⊕ (X.ports ⊕ PEmpty)) ⊕
      (X.ports ⊕ (Y.ports ⊕ X.ports)) := Embedding.inl.trans Embedding.inl
  let iQ : (tensorObj X unit).ports ↪ ((PEmpty ⊕ X.ports) ⊕ (X.ports ⊕ PEmpty)) ⊕
      (X.ports ⊕ (Y.ports ⊕ X.ports)) := Embedding.inr.trans Embedding.inl
  let iS : (tensorObj X (tensorObj Y X)).ports ↪ ((PEmpty ⊕ X.ports) ⊕ (X.ports ⊕ PEmpty)) ⊕
      (X.ports ⊕ (Y.ports ⊕ X.ports)) := Embedding.inr
  have hRS : ∀ a b, iR a ≠ iS b := fun _ _ h => by cases h
  have hRQ : ∀ a b, iR a ≠ iQ b := fun _ _ h => by cases h
  have hSQ : ∀ a b, iS a ≠ iQ b := fun _ _ h => by cases h
  apply relabel_injective (sumElimEmbedding iR iQ hRQ)
  rw [comp_def, relabel_comp iR iS iQ hRS hRQ hSQ, comp_wires_series]
  simp only [tensorHom_series, id_eq_wires, wires_series, coevaluation_series, evaluation_series,
    map_add, map_sum, relabel_signedWire, Fintype.sum_sum_type, Finset.univ_eq_empty,
    Finset.sum_empty, zero_add]
  let src : X.ports ↪ _ := Embedding.inr.trans iR
  let tgt : X.ports ↪ _ := Embedding.inl.trans iQ
  let n₁ : X.ports ↪ _ := Embedding.inl.trans iS
  let ny : Y.ports ↪ _ := (Embedding.inl.trans Embedding.inr).trans iS
  let n₂ : X.ports ↪ _ := (Embedding.inr.trans Embedding.inr).trans iS
  let nyp : X.ports ↪ _ := p.toEquiv.toEmbedding.trans ny
  show execute (Set.range iS)
      ((∑ a, signedWire wire (X.sign a) (nyp a) (n₁ a) +
          ∑ a, signedWire wire (X.sign a) (src a) (n₂ a)) +
        (∑ a, signedWire wire (X.sign a) (n₁ a) (tgt a) +
          ∑ a, signedWire wire (X.sign a) (n₂ a) (nyp a))) =
      ∑ a, signedWire wire (X.sign a) (src a) (tgt a)
  have hrange : Set.range iS = Set.range n₂ ∪ Set.range nyp ∪ Set.range n₁ := by
    ext x
    constructor
    · rintro ⟨a | (b | a), rfl⟩
      · exact .inr ⟨a, rfl⟩
      · refine .inl (.inr ⟨p.toEquiv.symm b, ?_⟩)
        simp only [nyp, Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
        rfl
      · exact .inl (.inl ⟨a, rfl⟩)
    · rintro ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      · exact ⟨Sum.inr (Sum.inr a), rfl⟩
      · exact ⟨Sum.inr (Sum.inl (p.toEquiv a)), rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
  rw [hrange, add_comm (∑ a, signedWire wire (X.sign a) (nyp a) (n₁ a)),
    add_comm (∑ a, signedWire wire (X.sign a) (n₁ a) (tgt a))]
  exact execute_wires_path X.sign src n₂ nyp n₁ tgt (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-- The exact pairing of a pairing, Mathlib's `ExactPairing`: the zigzag identities. -/
@[instance_reducible]
noncomputable def Pairing.exactPairing (p : Pairing X Y) : ExactPairing X Y where
  coevaluation' := coevaluation p
  evaluation' := evaluation p
  coevaluation_evaluation' := by
    rw [← Category.assoc]
    exact coevaluation_evaluation p
  evaluation_coevaluation' := by
    rw [← Category.assoc]
    exact evaluation_coevaluation p

/-- Paper III's `cup_R : I → R* ⊗ R` is the wires of `id_R`, placed in `R* ⊗ R`. -/
theorem coevaluation_ofDual_series (R : Prog Series) :
    (coevaluation (Pairing.ofDual R)).series = relabel Embedding.inr (𝟙 R : R ⟶ R).series := by
  rw [coevaluation_series, id_eq_wires, wires_series, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [relabel_signedWire]
  exact signedWire_flip ..

/-- Paper III's `cap_R : R ⊗ R* → I` is the wires of `id_R`, placed in `R ⊗ R*`. -/
theorem evaluation_ofDual_series (R : Prog Series) :
    (evaluation (Pairing.ofDual R)).series = relabel Embedding.inl (𝟙 R : R ⟶ R).series := by
  rw [evaluation_series, id_eq_wires, wires_series, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [relabel_signedWire]
  exact signedWire_flip ..

/-- `R*` is a right dual of `R`. -/
noncomputable instance exactPairingDual (R : Prog Series) : ExactPairing R (dual R) :=
  (Pairing.toDual R).exactPairing

/-- `R*` is a left dual of `R`, with Paper III's `cup_R` and `cap_R`. -/
noncomputable instance exactPairingOfDual (R : Prog Series) : ExactPairing (dual R) R :=
  (Pairing.ofDual R).exactPairing

noncomputable instance (R : Prog Series) : HasRightDual R := ⟨dual R⟩

noncomputable instance (R : Prog Series) : HasLeftDual R := ⟨dual R⟩

/-- **Theorem 2.8 (LOG-008), step *Duality*.** Every interface has its dual on both sides; with
`SymmetricCategory (Prog Series)`, `Prog` is compact closed. -/
noncomputable instance : RigidCategory (Prog Series) := {}

end Prog

end Contraction.Logic
