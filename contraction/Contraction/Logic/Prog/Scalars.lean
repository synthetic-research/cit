import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.Endomorphism
import Contraction.Logic.Prog.Duality

/-!
# The scalars of Prog

Paper III (Logic) at 964c2c6a, the step *Scalars* of the proof of Theorem 2.8 (LOG-008) and the
parts of Lemma 2.13 (LOG-013) that follow from the rules of execution of `ExecutionRules`
(`Contraction/Logic/Prog/Rules.lean`), for the category `Prog` of
`Contraction/Logic/Prog/Duality.lean`.

**Scalars.** A scalar is a morphism `I → I`. Its series is over no symbols, so it has no literal,
and every series without literals, over any type of symbols, is a scalar relabelled
(`Prog.exists_scalar_relabel`). Scalars compose by addition (`Prog.scalar_comp_series`): the
executed interface `I` has no ports, and executing nothing changes nothing (`execute_empty`, the
first part of staging (X2)). The identity of `I` is `0` (`Prog.id_unit_series`). So under
composition the scalars are the commutative monoid of the series over no symbols
(`Prog.scalarsMulEquiv`), the first claim of Lemma 2.13(1).

**The action.** A scalar `s` acts on every hom-set by `f ↦ f + s` (`Prog.Hom.addScalar`), and
composition commutes with the action, `g ∘ (f + s) = (g ∘ f) + s = (g + s) ∘ f`
(`Prog.addScalar_comp`, `Prog.comp_addScalar`), by independent parts (X3): Lemma 2.13(3).

**Dimension.** `dim R = cap_R ∘ swap ∘ cup_R` (`Prog.dim`), and `dim I = 0`
(`Prog.dim_unit_series`), the second claim of Lemma 2.13(5).

**What the rules do not give.** They hold in the one-point model, in which every series is `0`
(`ExecutionRules.onePoint`), and there every scalar is the identity of `I`
(`Prog.onePoint_scalar_eq_id`). So the rest of Lemma 2.13(1), `[ ] ≠ 0`, and `dim R ≠ 0` for
`R ≠ I` in (5) need further rules. Zero-sum-freeness in (1), the absorbing scalar `s_∞` of (2)
and the vacuum (4) also need rules that `ExecutionRules` does not state: about weights for the
first two, and about clauses without literals for the third.

It uses the core's `TranscendentalSyntax.Sign`.
-/

namespace Contraction.Logic

open TranscendentalSyntax (Sign)
open Function (Embedding)
open CategoryTheory ExecutionRules
open scoped MonoidalCategory

universe u v

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {R S Q : Prog Series}

/-- Executing an interface without ports changes nothing: composing through such an interface
adds the two series, placed in any type of symbols. -/
theorem relabel_comp_of_isEmpty [IsEmpty S.ports] {Ω : Type u} (iR : R.ports ↪ Ω)
    (iS : S.ports ↪ Ω) (iQ : Q.ports ↪ Ω) (hRS : ∀ a b, iR a ≠ iS b) (hRQ : ∀ a b, iR a ≠ iQ b)
    (hSQ : ∀ a b, iS a ≠ iQ b) (f : R ⟶ S) (g : S ⟶ Q) :
    relabel (sumElimEmbedding iR iQ hRQ) (f ≫ g).series =
      relabel (sumElimEmbedding iR iS hRS) f.series +
        relabel (sumElimEmbedding iS iQ hSQ) g.series := by
  rw [comp_def, relabel_comp iR iS iQ hRS hRQ hSQ, Set.range_eq_empty, execute_empty]

/-- A series over no symbols has no literal. -/
theorem not_hasLiteral_of_isEmpty {α : Type u} [IsEmpty α] (σ : Series α) (a : α) (s : Sign) :
    ¬HasLiteral σ a s :=
  isEmptyElim a

/-- **Scalars compose by addition** (Theorem 2.8, LOG-008, step *Scalars*):
`t ∘ s = (s + t)_∅ = s + t`. -/
theorem scalar_comp_series (s t : (unit : Prog Series) ⟶ unit) :
    (s ≫ t).series = s.series + t.series := by
  have h := relabel_comp_of_isEmpty (R := unit) (S := unit) (Q := unit)
    (Ω := (unit : Prog Series).ports ⊕ (unit : Prog Series).ports) Embedding.inl
    Embedding.ofIsEmpty Embedding.inr (fun a => isEmptyElim a) (fun a => isEmptyElim a)
    (fun a => isEmptyElim a) s t
  have e : ∀ (e₁ : (unit : Prog Series).ports ⊕ (unit : Prog Series).ports ↪
      (unit : Prog Series).ports ⊕ (unit : Prog Series).ports) (σ : Series _),
      relabel e₁ σ = σ := fun e₁ σ =>
    (relabel_congr (e' := Embedding.refl _) (fun a => isEmptyElim a) σ).trans (relabel_refl σ)
  rwa [e, e, e] at h

/-- Composition of scalars is commutative. -/
theorem scalar_comp_comm (s t : (unit : Prog Series) ⟶ unit) : s ≫ t = t ≫ s := by
  ext1
  rw [scalar_comp_series, scalar_comp_series, add_comm]

/-- **The scalars of `Prog`** are the series over no symbols, and they form the commutative
monoid `(Sc, +, 0)` under composition (Lemma 2.13(1), LOG-013, first claim). Mathlib's `End`
multiplies in the order of `Function.comp`. -/
noncomputable def scalarsMulEquiv :
    End (𝟙_ (Prog Series)) ≃* Multiplicative (Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) where
  toFun s := Multiplicative.ofAdd (Hom.series s.asHom)
  invFun σ := End.of ⟨σ.toAdd, fun a => by rcases a with a | a <;> exact PEmpty.elim a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' s t := by
    show Multiplicative.ofAdd (Hom.series (t.asHom ≫ s.asHom)) = _
    rw [scalar_comp_series, add_comm, ofAdd_add]

/-- Every series without literals, over any type of symbols, is a scalar relabelled. -/
theorem exists_scalar_relabel {α : Type u} (σ : Series α) (h : ∀ a s, ¬HasLiteral σ a s) :
    ∃ c : (unit : Prog Series) ⟶ unit, relabel Embedding.ofIsEmpty c.series = σ := by
  obtain ⟨τ, hτ⟩ := exists_relabel
    (Embedding.ofIsEmpty : (unit : Prog Series).ports ⊕ (unit : Prog Series).ports ↪ α) σ
    fun b s hb => (h b s hb).elim
  exact ⟨⟨τ, fun a => isEmptyElim a⟩, hτ⟩

/-! ### The action of scalars -/

/-- **The action of a scalar** `s` on a morphism `f`: `f + s` (Lemma 2.13(3), LOG-013). -/
def Hom.addScalar (f : R ⟶ S) (s : (unit : Prog Series) ⟶ unit) : R ⟶ S where
  series := f.series + relabel Embedding.ofIsEmpty s.series
  liesOn := f.liesOn.add fun _ _ h => by
    obtain ⟨a, -, -⟩ := (hasLiteral_relabel _).1 h
    exact isEmptyElim a

theorem Hom.addScalar_series (f : R ⟶ S) (s : (unit : Prog Series) ⟶ unit) :
    (f.addScalar s).series = f.series + relabel Embedding.ofIsEmpty s.series := rfl

theorem Hom.addScalar_id (f : R ⟶ S) : f.addScalar (𝟙 unit) = f := by
  ext1
  rw [Hom.addScalar_series, id_unit_series, map_zero, add_zero]

theorem Hom.addScalar_addScalar (f : R ⟶ S) (s t : (unit : Prog Series) ⟶ unit) :
    (f.addScalar s).addScalar t = f.addScalar (s ≫ t) := by
  ext1
  rw [Hom.addScalar_series, Hom.addScalar_series, Hom.addScalar_series, scalar_comp_series,
    map_add, add_assoc]

/-- A relabelled scalar has no literal. -/
theorem noLiteralOn_relabel_scalar {α : Type u} (e : (unit : Prog Series).ports ⊕
    (unit : Prog Series).ports ↪ α) (s : (unit : Prog Series) ⟶ unit) (T : Set α) :
    NoLiteralOn (relabel e s.series) T :=
  noLiteralOn_relabel fun a => isEmptyElim a

/-- **Composition commutes with the action of scalars** (Lemma 2.13(3), LOG-013), first half:
`g ∘ (f + s) = (g ∘ f) + s`, by independent parts (X3). -/
theorem addScalar_comp (f : R ⟶ S) (s : (unit : Prog Series) ⟶ unit) (g : S ⟶ Q) :
    f.addScalar s ≫ g = (f ≫ g).addScalar s := by
  ext1
  let iR : R.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inl.trans Embedding.inl
  let iQ : Q.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inr.trans Embedding.inl
  let iS : S.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inr
  have hRS : ∀ a b, iR a ≠ iS b := fun _ _ h => by cases h
  have hRQ : ∀ a b, iR a ≠ iQ b := fun _ _ h => by cases h
  have hSQ : ∀ a b, iS a ≠ iQ b := fun _ _ h => by cases h
  apply relabel_injective (sumElimEmbedding iR iQ hRQ)
  rw [Hom.addScalar_series, map_add, comp_def, comp_def, relabel_comp iR iS iQ hRS hRQ hSQ,
    relabel_comp iR iS iQ hRS hRQ hSQ, Hom.addScalar_series, map_add, relabel_relabel,
    relabel_relabel, add_right_comm,
    execute_add_of_noLiteralOn' _ _ (noLiteralOn_relabel_scalar _ s _)]
  congr 1
  exact relabel_congr (fun a => isEmptyElim a) _

/-- **Composition commutes with the action of scalars** (Lemma 2.13(3), LOG-013), second half:
`(g + s) ∘ f = (g ∘ f) + s`. -/
theorem comp_addScalar (f : R ⟶ S) (g : S ⟶ Q) (s : (unit : Prog Series) ⟶ unit) :
    f ≫ g.addScalar s = (f ≫ g).addScalar s := by
  ext1
  let iR : R.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inl.trans Embedding.inl
  let iQ : Q.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inr.trans Embedding.inl
  let iS : S.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inr
  have hRS : ∀ a b, iR a ≠ iS b := fun _ _ h => by cases h
  have hRQ : ∀ a b, iR a ≠ iQ b := fun _ _ h => by cases h
  have hSQ : ∀ a b, iS a ≠ iQ b := fun _ _ h => by cases h
  apply relabel_injective (sumElimEmbedding iR iQ hRQ)
  rw [Hom.addScalar_series, map_add, comp_def, comp_def, relabel_comp iR iS iQ hRS hRQ hSQ,
    relabel_comp iR iS iQ hRS hRQ hSQ, Hom.addScalar_series, map_add, relabel_relabel,
    relabel_relabel, ← add_assoc,
    execute_add_of_noLiteralOn' _ _ (noLiteralOn_relabel_scalar _ s _)]
  congr 1
  exact relabel_congr (fun a => isEmptyElim a) _

/-! ### Dimension -/

/-- **The dimension** `dim R = cap_R ∘ swap ∘ cup_R` of Example 2.9 (LOG-009). -/
noncomputable def dim (R : Prog Series) : (unit : Prog Series) ⟶ unit :=
  coevaluation (Pairing.ofDual R) ≫ (wires (Relabelling.swap (dual R) R) :
    tensorObj (dual R) R ⟶ tensorObj R (dual R)) ≫ evaluation (Pairing.ofDual R)

/-- Through an interface without ports, `0` composed with `0` is `0`. -/
theorem comp_series_eq_zero [IsEmpty S.ports] (f : R ⟶ S) (g : S ⟶ Q) (hf : f.series = 0)
    (hg : g.series = 0) : (f ≫ g).series = 0 := by
  let iR : R.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inl.trans Embedding.inl
  let iQ : Q.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inr.trans Embedding.inl
  let iS : S.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inr
  have hRQ : ∀ a b, iR a ≠ iQ b := fun _ _ h => by cases h
  apply relabel_injective (sumElimEmbedding iR iQ hRQ)
  rw [relabel_comp_of_isEmpty iR iS iQ (fun _ _ h => by cases h) hRQ (fun _ _ h => by cases h),
    hf, hg, map_zero, map_zero, map_zero, add_zero]

/-- `dim I = 0` (Lemma 2.13(5), LOG-013, second claim). -/
theorem dim_unit_series : (dim (unit : Prog Series)).series = 0 := by
  have : IsEmpty (dual (unit : Prog Series)).ports := inferInstanceAs (IsEmpty PEmpty)
  refine comp_series_eq_zero _ _ ?_ (comp_series_eq_zero _ _ ?_ ?_)
  · rw [coevaluation_series]
    exact Fintype.sum_empty _
  · rw [wires_series]
    exact Fintype.sum_empty _
  · rw [evaluation_series]
    exact Fintype.sum_empty _

end Prog

/-! ### The one-point model -/

/-- **The one-point model** of the rules of execution: every series is `0`. -/
instance ExecutionRules.onePoint : ExecutionRules (fun _ : Type u => PUnit.{v + 1}) where
  relabel _ := 0
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  relabel_injective _ _ _ _ := rfl
  HasLiteral _ _ _ := False
  not_hasLiteral_zero _ _ h := h
  hasLiteral_add h := h.elim
  hasLiteral_relabel _ := ⟨False.elim, fun ⟨_, _, h⟩ => h⟩
  exists_relabel _ _ _ := ⟨PUnit.unit, rfl⟩
  wire _ _ := PUnit.unit
  relabel_wire _ _ _ := rfl
  hasLiteral_wire h := h.elim
  execute _ σ := σ
  hasLiteral_execute h := h.elim
  execute_empty _ := rfl
  execute_add_execute _ _ _ _ _ := rfl
  execute_union _ _ _ _ _ _ _ := rfl
  relabel_execute _ _ _ := rfl
  execute_add_wires _ _ _ := rfl

/-- In the one-point model every scalar is the identity of `I`, so `dim R = 0` for every `R`: the
rules of execution alone give neither `[ ] ≠ 0` (Lemma 2.13(1), LOG-013) nor `dim R ≠ 0` for
`R ≠ I` (Lemma 2.13(5)). -/
theorem Prog.onePoint_scalar_eq_id
    (s : (Prog.unit : Prog (fun _ : Type u => PUnit.{v + 1})) ⟶ Prog.unit) :
    s = 𝟙 Prog.unit :=
  Prog.hom_ext rfl

end Contraction.Logic
