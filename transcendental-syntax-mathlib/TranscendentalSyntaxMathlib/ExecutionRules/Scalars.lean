import Mathlib.Algebra.Group.PUnit
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.CategoryTheory.Endomorphism
import TranscendentalSyntaxMathlib.ExecutionRules.Duality

/-!
# The scalars of Prog

Paper III (Logic) at 964c2c6a, the step *Scalars* of the proof of Theorem 2.8 (LOG-008) and the
parts of Lemma 2.13 (LOG-013) that follow from the rules of execution of `ExecutionRules`
(`TranscendentalSyntaxMathlib/ExecutionRules/Rules.lean`), for the category `Prog` of
`TranscendentalSyntaxMathlib/ExecutionRules/Duality.lean`.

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
(`Prog.dim_unit_series`), the second claim of Lemma 2.13(5). For every `R`,
`dim R = |R| · loop` (`Prog.dim_series`), where the loop is the scalar that executing a cycle of
two wires leaves (`Prog.loop`), whatever its sign (`Prog.cycle_eq`): by independent parts (X3)
the dimension splits into one cycle for each port (`ExecutionRules.execute_biUnion_sum`). That
the loop is `∞ · [ ]`, the first claim of Lemma 2.13(5), is the count of Example 2.9 (LOG-009),
which the rules do not give.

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

namespace ExecutionRules

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {α : Type u}

/-- **Independent parts (X3) for finitely many parts**: when no part has a literal on the set of
another, executing the union of the sets executes each part on its own set. -/
theorem execute_biUnion_sum {ι : Type*} (t : Finset ι) (R : ι → Set α) (σ : ι → Series α)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → NoLiteralOn (σ i) (R j)) :
    execute (⋃ i ∈ t, R i) (∑ i ∈ t, σ i) = ∑ i ∈ t, execute (R i) (σ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [execute_empty]
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Finset.sum_insert ha,
      execute_add_execute_of_noLiteralOn, ih]
    · exact fun i hi j hj hij =>
        h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    · intro x hx s hs
      obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.1 hx
      exact h a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj)
        (fun e => ha (e ▸ hj)) x hx s hs
    · exact NoLiteralOn.sum _ fun i hi => h i (Finset.mem_insert_of_mem hi) a
        (Finset.mem_insert_self a t) (fun e => ha (e ▸ hi))

end ExecutionRules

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

/-- The cycle of two wires of the sign `s` between the two symbols of `PUnit ⊕ PUnit`. -/
def cycle (s : Sign) : Series (PUnit.{u + 1} ⊕ PUnit.{u + 1}) :=
  signedWire wire s (Sum.inl PUnit.unit) (Sum.inr PUnit.unit) +
    signedWire wire s (Sum.inr PUnit.unit) (Sum.inl PUnit.unit)

/-- The cycle does not depend on the sign. -/
theorem cycle_eq (s : Sign) : (cycle s : Series _) = cycle .pos := by
  cases s
  · rfl
  · show cycle Sign.pos.flip = _
    rw [cycle, cycle, signedWire_flip, signedWire_flip, add_comm]

/-- **The loop**: the scalar that executing a cycle of two wires leaves. -/
noncomputable def loop : (unit : Prog Series) ⟶ unit where
  series := restrict Embedding.ofIsEmpty
    (execute Set.univ (cycle .pos : Series (PUnit.{u + 1} ⊕ PUnit.{u + 1})))
  liesOn := fun a => isEmptyElim a

theorem relabel_loop :
    relabel Embedding.ofIsEmpty (loop : (unit : Prog Series) ⟶ unit).series =
      execute Set.univ (cycle .pos : Series (PUnit.{u + 1} ⊕ PUnit.{u + 1})) :=
  relabel_restrict _ fun b _ h => ((hasLiteral_execute h).1 (Set.mem_univ b)).elim

/-- **`dim R = |R| · loop`**: by independent parts (X3) the dimension splits into one cycle of
two wires for each port. -/
theorem dim_series (R : Prog Series) :
    (dim R).series = Fintype.card R.ports • (loop : (unit : Prog Series) ⟶ unit).series := by
  let iR : (unit : Prog Series).ports ↪ R.ports ⊕ R.ports := Embedding.ofIsEmpty
  let iQ : (unit : Prog Series).ports ↪ R.ports ⊕ R.ports := Embedding.ofIsEmpty
  let iS : (tensorObj (dual R) R).ports ↪ R.ports ⊕ R.ports := Embedding.refl _
  have hRS : ∀ a b, iR a ≠ iS b := fun a => isEmptyElim a
  have hRQ : ∀ a b, iR a ≠ iQ b := fun a => isEmptyElim a
  have hSQ : ∀ a b, iS a ≠ iQ b := fun _ b => isEmptyElim b
  let k : R.ports → (PUnit.{u + 1} ⊕ PUnit.{u + 1} ↪ R.ports ⊕ R.ports) := fun a =>
    sumElimEmbedding (Embedding.punit (Sum.inr a)) (Embedding.punit (Sum.inl a))
      (fun _ _ h => by cases h)
  have hk : ∀ a, (relabel (k a) (cycle (R.sign a).flip) : Series (R.ports ⊕ R.ports)) =
      signedWire wire (R.sign a).flip (Sum.inr a) (Sum.inl a) +
        signedWire wire (R.sign a).flip (Sum.inl a) (Sum.inr a) := fun a => by
    rw [cycle, map_add, relabel_signedWire, relabel_signedWire]
    rfl
  apply relabel_injective (sumElimEmbedding iR iQ hRQ)
  unfold dim
  rw [comp_def, relabel_comp iR iS iQ hRS hRQ hSQ, wires_comp_series]
  simp only [coevaluation_series, evaluation_series, map_sum, relabel_signedWire]
  show execute (Set.range iS)
      (∑ a, signedWire wire (R.sign a).flip (Sum.inr a) (Sum.inl a) +
        ∑ a, signedWire wire (R.sign a).flip (Sum.inl a) (Sum.inr a)) = _
  have hS : Set.range iS = ⋃ a ∈ (Finset.univ : Finset R.ports), Set.range (k a) := by
    ext x
    constructor
    · rintro ⟨a | a, rfl⟩
      · exact Set.mem_iUnion₂.2 ⟨a, Finset.mem_univ a, Sum.inr PUnit.unit, rfl⟩
      · exact Set.mem_iUnion₂.2 ⟨a, Finset.mem_univ a, Sum.inl PUnit.unit, rfl⟩
    · intro hx
      obtain ⟨a, -, y, rfl⟩ := Set.mem_iUnion₂.1 hx
      exact ⟨k a y, rfl⟩
  have hterm : ∀ a, execute (Set.range (k a))
      (relabel (k a) (cycle (R.sign a).flip) : Series (R.ports ⊕ R.ports)) =
      relabel (sumElimEmbedding iR iQ hRQ) (loop : (unit : Prog Series) ⟶ unit).series :=
    fun a => by
      rw [← Set.image_univ, ← relabel_execute, cycle_eq, ← relabel_loop, relabel_relabel]
      exact relabel_congr (fun x => isEmptyElim x) _
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => (hk a).symm, hS,
    execute_biUnion_sum, Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const,
    Finset.card_univ, map_nsmul]
  intro i _ j _ hij
  refine noLiteralOn_relabel fun y _ _ hy => ?_
  obtain ⟨z, hz⟩ := hy
  rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases z with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> cases hz <;> exact hij rfl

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
