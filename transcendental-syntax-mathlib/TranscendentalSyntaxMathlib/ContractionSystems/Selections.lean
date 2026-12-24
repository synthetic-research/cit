import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.Sym.Sym2

/-!
# Selections

Paper I (Structure) at main 0e8f3800, Section 4.2: selections and their composite
(Definition 4.7, `def:selection`, STR-050), and part (1) of Lemma 4.9, *Selections form a monoid*
(`lem:selection-monoid`, STR-052).

* `Selection`: a number of marks `marks t` for each unordered pair of types `t`, and a set
  `required` of required types. Paper I gives marks to the pairs of complementary types; here every
  pair of types has marks, and the constructions that use a selection read them only at the pairs
  of a matching, whose types are complementary.
* `Selection.NoEndIn q t`: no type of `t` is in `q`.
* The composite `σ * σ'`, first `σ` and then `σ'`, is Paper I's `σ · σ'`: it adds the marks of
  `σ'` to the pairs with no end in the required types of `σ`, and requires the types that either
  requires (`marks_mul`, `required_mul`).
* `Selection.instMonoid`: Lemma 4.9(1), the selections form a monoid with unit `(0, ∅)`.

Parts (2) and (3) of the lemma are not stated here: (2) speaks of selections with marks on the
complementary pairs only, and (3) of multiplicities. No package or core declaration is used.
-/

namespace Contraction

open scoped Classical

universe w'

/-- **Selections** (Paper I, Definition 4.7, `def:selection`, STR-050): marks for each unordered
pair of types, and a set of required types. -/
@[ext]
structure Selection (Ty : Type w') where
  /-- The number of marks of a pair of types. -/
  marks : Sym2 Ty → ℕ
  /-- The required types. -/
  required : Set Ty

namespace Selection

variable {Ty : Type w'}

/-- No type of the pair `t` is in `q`: `t` has no end in `q`. -/
def NoEndIn (q : Set Ty) (t : Sym2 Ty) : Prop := ∀ a ∈ t, a ∉ q

theorem noEndIn_union {q q' : Set Ty} {t : Sym2 Ty} :
    NoEndIn (q ∪ q') t ↔ NoEndIn q t ∧ NoEndIn q' t := by
  simp only [NoEndIn, Set.mem_union, not_or]
  exact ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
    fun h a ha => ⟨h.1 a ha, h.2 a ha⟩⟩

/-- The unit selection `(0, ∅)`: no marks and no required type. -/
instance : One (Selection Ty) := ⟨⟨0, ∅⟩⟩

/-- The composite `σ · σ'` of Paper I, first `σ` and then `σ'`:
`(m ⊕_q m'){ℓ, ℓ'} = m{ℓ, ℓ'} + [ℓ, ℓ' ∉ q] m'{ℓ, ℓ'}`, and the union of the required types. -/
noncomputable instance : Mul (Selection Ty) :=
  ⟨fun σ σ' => ⟨fun t => σ.marks t + if NoEndIn σ.required t then σ'.marks t else 0,
    σ.required ∪ σ'.required⟩⟩

@[simp]
theorem marks_one (t : Sym2 Ty) : (1 : Selection Ty).marks t = 0 := rfl

@[simp]
theorem required_one : (1 : Selection Ty).required = ∅ := rfl

theorem marks_mul (σ σ' : Selection Ty) (t : Sym2 Ty) :
    (σ * σ').marks t = σ.marks t + if NoEndIn σ.required t then σ'.marks t else 0 := rfl

@[simp]
theorem required_mul (σ σ' : Selection Ty) : (σ * σ').required = σ.required ∪ σ'.required :=
  rfl

theorem marks_mul_of_noEndIn (σ σ' : Selection Ty) {t : Sym2 Ty} (h : NoEndIn σ.required t) :
    (σ * σ').marks t = σ.marks t + σ'.marks t := by
  rw [marks_mul, ite_eq_left h]

theorem marks_mul_of_not_noEndIn (σ σ' : Selection Ty) {t : Sym2 Ty}
    (h : ¬NoEndIn σ.required t) : (σ * σ').marks t = σ.marks t := by
  rw [marks_mul, ite_eq_right h, add_zero]

/-- **Lemma 4.9(1)** (Paper I, `lem:selection-monoid`, STR-052): the selections form a monoid
under composition, with unit `(0, ∅)`. -/
noncomputable instance instMonoid : Monoid (Selection Ty) where
  mul_assoc σ₁ σ₂ σ₃ := by
    ext t
    · simp only [marks_mul, required_mul, noEndIn_union]
      by_cases h₁ : NoEndIn σ₁.required t <;> by_cases h₂ : NoEndIn σ₂.required t <;>
        simp [h₁, h₂, add_assoc]
    · simp [Set.union_assoc]
  one_mul σ := by
    ext t
    · simp [marks_mul, NoEndIn]
    · simp
  mul_one σ := by
    ext t
    · simp [marks_mul]
    · simp

end Selection

end Contraction
