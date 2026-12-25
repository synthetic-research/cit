import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Sym.Sym2

/-!
# Selections

Selections and their composite, with marks in any additive monoid: Paper II (Algebra) at main
6645cdbf, Definition 4.1 (ALG-027), the composite of Definition 5.4 (ALG-045) and the monoid of
Theorem 5.6(1) (ALG-340); Paper I (Structure) at main 6645cdbf, Definition 4.7 (STR-050) and
Lemma 4.9(1) (STR-052), whose selections have marks in `ℕ`.

* `IsFree R e`: no type of the pair of types `e` lies in `R`; the pair is *free* relative to `R`,
  and *forced* otherwise (Paper II, Definition 5.2, ALG-043; Paper I, Definition 4.8, STR-051).
* `Selection k Ty`: marks `m` in `k` on every set of at most two types, and a set `q` of *required*
  types. The papers give marks to the complementary pairs only; the constructions that read a
  selection read its marks only there. Paper I's selections are `Selection ℕ Ty`.
* The composite `σ · σ' = (m + [no type in q] m', q ∪ q')`, first `σ` and then `σ'` (`freeMarks`
  for `[no type in q] m'`), makes the selections a monoid with unit `(0, ∅)` when `k` is an
  additive monoid (`Selection.instMonoid`).
* `Selection.castMarks`: the selection with marks in `k` of a selection with marks in `ℕ`, which
  keeps composites (`castMarks_mul`).

No package or core declaration is used.
-/

namespace Contraction

/-- Relative to a set of types `R`, a pair of types `e` is *free* when no type of `e` lies in `R`,
and *forced* otherwise (Paper II, Definition 5.2, ALG-043; Paper I, Definition 4.8, STR-051; in
the words of Paper I's Definition 4.7, STR-050, a forced pair has an end in `R`). -/
def IsFree {Ty : Type*} (R : Set Ty) (e : Sym2 Ty) : Prop := ∀ a ∈ e, a ∉ R

theorem isFree_union_iff {Ty : Type*} {q q' : Set Ty} {e : Sym2 Ty} :
    IsFree (q ∪ q') e ↔ IsFree q e ∧ IsFree q' e :=
  ⟨fun h => ⟨fun a ha haq => h a ha (Or.inl haq), fun a ha haq => h a ha (Or.inr haq)⟩,
    fun h a ha haq => haq.elim (h.1 a ha) (h.2 a ha)⟩

theorem isFree_empty {Ty : Type*} (e : Sym2 Ty) : IsFree (∅ : Set Ty) e :=
  fun a _ => Set.notMem_empty a

/-- A **selection** `σ = (m, q)` (Paper II, Definition 4.1, ALG-027; Paper I, Definition 4.7,
STR-050): marks `m` on the complementary pairs and a set `q` of *required* types. The marks are
given on every set of at most two types; the constructions read them only on complementary
pairs. -/
@[ext]
structure Selection (k Ty : Type*) where
  /-- The marks `m`. -/
  marks : Sym2 Ty → k
  /-- The required types `q`. -/
  required : Set Ty

namespace Selection

variable {k Ty : Type*} [AddMonoid k]

open Classical in
/-- The marks `[no type in q] m`: the marks of `m` on the pairs with no type in `q`, and `0` on
the others. -/
noncomputable def freeMarks (q : Set Ty) (m : Sym2 Ty → k) : Sym2 Ty → k :=
  fun e => if IsFree q e then m e else 0

theorem freeMarks_of_isFree {q : Set Ty} {m : Sym2 Ty → k} {e : Sym2 Ty}
    (h : IsFree q e) : freeMarks q m e = m e :=
  ite_eq_left h

theorem freeMarks_of_not_isFree {q : Set Ty} {m : Sym2 Ty → k} {e : Sym2 Ty}
    (h : ¬ IsFree q e) : freeMarks q m e = 0 :=
  ite_eq_right h

theorem isFree_of_freeMarks_ne_zero {q : Set Ty} {m : Sym2 Ty → k} {e : Sym2 Ty}
    (h : freeMarks q m e ≠ 0) : IsFree q e := by
  by_contra h'
  exact h (freeMarks_of_not_isFree h')

theorem freeMarks_add (q : Set Ty) (m m' : Sym2 Ty → k) :
    freeMarks q (m + m') = freeMarks q m + freeMarks q m' := by
  funext e
  by_cases h : IsFree q e
  · rw [Pi.add_apply, freeMarks_of_isFree h, freeMarks_of_isFree h, freeMarks_of_isFree h,
      Pi.add_apply]
  · rw [Pi.add_apply, freeMarks_of_not_isFree h, freeMarks_of_not_isFree h,
      freeMarks_of_not_isFree h, add_zero]

theorem freeMarks_zero (q : Set Ty) : freeMarks q (0 : Sym2 Ty → k) = 0 := by
  funext e
  by_cases h : IsFree q e
  · rw [freeMarks_of_isFree h]
  · rw [freeMarks_of_not_isFree h, Pi.zero_apply]

theorem freeMarks_empty (m : Sym2 Ty → k) : freeMarks ∅ m = m :=
  funext fun e => freeMarks_of_isFree (isFree_empty e)

/-- `[no type in q] [no type in q'] = [no type in q ∪ q']`. -/
theorem freeMarks_freeMarks (q q' : Set Ty) (m : Sym2 Ty → k) :
    freeMarks q (freeMarks q' m) = freeMarks (q ∪ q') m := by
  funext e
  by_cases h : IsFree q e
  · by_cases h' : IsFree q' e
    · rw [freeMarks_of_isFree h, freeMarks_of_isFree h',
        freeMarks_of_isFree (isFree_union_iff.2 ⟨h, h'⟩)]
    · rw [freeMarks_of_isFree h, freeMarks_of_not_isFree h',
        freeMarks_of_not_isFree fun h'' => h' (isFree_union_iff.1 h'').2]
  · rw [freeMarks_of_not_isFree h, freeMarks_of_not_isFree fun h'' => h (isFree_union_iff.1 h'').1]

/-- **The monoid of selections** (Paper II, Theorem 5.6(1), ALG-340, with Definition 5.4,
ALG-045; Paper I, Lemma 4.9(1), STR-052, for marks in `ℕ`): the composite
`σ · σ' = (m + [no type in q] m', q ∪ q')`, first `σ` and then `σ'`, is associative, with the
unit `(0, ∅)`. Associativity rests on `freeMarks_freeMarks`. -/
noncomputable instance instMonoid : Monoid (Selection k Ty) where
  mul σ σ' := ⟨σ.marks + freeMarks σ.required σ'.marks, σ.required ∪ σ'.required⟩
  one := ⟨0, ∅⟩
  mul_assoc σ σ' σ'' := by
    refine Selection.ext ?_ (Set.union_assoc _ _ _)
    show σ.marks + freeMarks σ.required σ'.marks + freeMarks (σ.required ∪ σ'.required) σ''.marks =
      σ.marks + freeMarks σ.required (σ'.marks + freeMarks σ'.required σ''.marks)
    rw [freeMarks_add, freeMarks_freeMarks, add_assoc]
  one_mul σ := by
    refine Selection.ext ?_ (Set.empty_union _)
    show 0 + freeMarks ∅ σ.marks = σ.marks
    rw [freeMarks_empty, zero_add]
  mul_one σ := by
    refine Selection.ext ?_ (Set.union_empty _)
    show σ.marks + freeMarks σ.required 0 = σ.marks
    rw [freeMarks_zero, add_zero]

theorem mul_marks (σ σ' : Selection k Ty) :
    (σ * σ').marks = σ.marks + freeMarks σ.required σ'.marks :=
  rfl

theorem mul_required (σ σ' : Selection k Ty) :
    (σ * σ').required = σ.required ∪ σ'.required :=
  rfl

theorem one_marks : (1 : Selection k Ty).marks = 0 :=
  rfl

theorem one_required : (1 : Selection k Ty).required = ∅ :=
  rfl

end Selection

namespace Selection

variable {k Ty : Type*} [AddMonoidWithOne k]

variable (k) in
/-- The selection with marks in `k` of a selection with marks in `ℕ`. -/
def castMarks (σ : Selection ℕ Ty) : Selection k Ty :=
  ⟨fun e => (σ.marks e : k), σ.required⟩

theorem castMarks_mul (σ σ' : Selection ℕ Ty) :
    castMarks k (σ * σ') = castMarks k σ * castMarks k σ' := by
  refine Selection.ext (funext fun e => ?_) rfl
  show ((σ.marks e + freeMarks σ.required σ'.marks e : ℕ) : k) =
    (σ.marks e : k) + freeMarks σ.required (fun e => (σ'.marks e : k)) e
  by_cases h : IsFree σ.required e
  · rw [freeMarks_of_isFree h, freeMarks_of_isFree h, Nat.cast_add]
  · rw [freeMarks_of_not_isFree h, freeMarks_of_not_isFree h, Nat.cast_add, Nat.cast_zero]

theorem castMarks_zero_mk (q : Set Ty) :
    castMarks k (⟨0, q⟩ : Selection ℕ Ty) = ⟨0, q⟩ :=
  Selection.ext (funext fun _ => Nat.cast_zero) rfl

theorem castMarks_indicator_mk (e : Sym2 Ty) (q : Set Ty) :
    castMarks k (⟨Set.indicator {e} 1, q⟩ : Selection ℕ Ty) = ⟨Set.indicator {e} 1, q⟩ := by
  refine Selection.ext (funext fun e' => ?_) rfl
  show ((Set.indicator {e} (1 : Sym2 Ty → ℕ) e' : ℕ) : k) = Set.indicator {e} (1 : Sym2 Ty → k) e'
  by_cases h : e' ∈ ({e} : Set (Sym2 Ty))
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, Pi.one_apply, Nat.cast_one]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Nat.cast_zero]

/-- With no type of `e` in `q`, `(0, q) · (1_e, ∅) = (1_e, q)`. -/
theorem zero_mk_mul_indicator_mk {q : Set Ty} {e : Sym2 Ty}
    (he : IsFree q e) :
    (⟨0, q⟩ : Selection k Ty) * ⟨Set.indicator {e} 1, ∅⟩ = ⟨Set.indicator {e} 1, q⟩ := by
  refine Selection.ext ?_ (Set.union_empty q)
  show (0 : Sym2 Ty → k) + freeMarks q (Set.indicator {e} (1 : Sym2 Ty → k)) =
    Set.indicator {e} 1
  rw [zero_add]
  funext e'
  by_cases h : e' = e
  · rw [h]
    exact freeMarks_of_isFree he
  · have h' : e' ∉ ({e} : Set (Sym2 Ty)) := h
    by_cases hf : IsFree q e'
    · rw [freeMarks_of_isFree hf]
    · rw [freeMarks_of_not_isFree hf, Set.indicator_of_notMem h']

/-- `(1_e, ∅) · (1_{e'}, ∅) = (1_e + 1_{e'}, ∅)`. -/
theorem indicator_mk_mul_indicator_mk (e e' : Sym2 Ty) :
    (⟨Set.indicator {e} 1, ∅⟩ : Selection k Ty) * ⟨Set.indicator {e'} 1, ∅⟩ =
      ⟨Set.indicator {e} 1 + Set.indicator {e'} 1, ∅⟩ := by
  refine Selection.ext ?_ (Set.union_empty ∅)
  show Set.indicator {e} 1 + freeMarks ∅ (Set.indicator {e'} (1 : Sym2 Ty → k)) =
    Set.indicator {e} 1 + Set.indicator {e'} 1
  rw [freeMarks_empty]

end Selection

end Contraction
