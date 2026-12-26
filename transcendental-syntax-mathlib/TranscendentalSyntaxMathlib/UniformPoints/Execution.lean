import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TranscendentalSyntax.Interactions.Sign

/-!
# Execution in one set of symbols

Paper III (Logic) at main c907da17 works in one set of symbols: a point of an interface `R` is a
series whose literals lie on `R`, with the signs of `R`, a test one with the opposite signs, and a
test `x` meets a point `u` in the scalar `(u + x)_R` (Definition 2.5, LOG-005; Definition 2.7,
LOG-007; Section 3.2). The proofs of Paper III's Lemma 5.3 (LOG-048) for tight types, and of the
lemmas behind Theorem 5.84 (LOG-194), use few rules of execution. This module states them as the
axioms of a class, `OneSetExecution`, so that those proofs hold for every model of them:

* the series form a commutative monoid under `+`, with the empty series `0` (Definition 2.5);
* a literal of `σ + τ` is one of `σ` or of `τ`, and `0` has none;
* **support**: `σ_R` has no literal on `R`, and its other literals are literals of `σ` (the step
  *Composition* of the proof of Theorem 2.8, LOG-008);
* **staging (X2)** of Lemma 2.6 (LOG-006): `σ_∅ = σ` and `(σ_R + τ)_S = (σ + τ)_{R ∪ S}` when `τ`
  has no literal on `R`;
* **independent parts (X3)** of Lemma 2.6: `(σ + τ)_{R ∪ S} = σ_R + τ_S` when `R` and `S` are
  disjoint, `σ` has no literal on `S` and `τ` none on `R`;
* the **wire** `[a^+(y), b^-(y)]` of two symbols, whose literals are `a^+` and `b^-`
  (Definition 2.7; Section 5, the paragraph "Formulas and proofs").

These are the rules of the class `ExecutionRules` (`ExecutionRules/Rules.lean`) at one type of
symbols, without relabelling and without the identity law: points are combined by `+`, so the
symmetry that places factors, and the order of the formulas of a sequent, cost nothing. The
identity law enters the proofs only at an axiom, and there it is a property of an interpretation
(`UniformPoints/Soundness.lean`). The series at 1 of `Lists/AtOne/` satisfy every axiom here
(`Series.heads_execution`, `Series.execution_noLiteralOn`, `Series.execution_empty`,
`Series.execution_staging`, `Series.execution_independent`).

* **Words for literals** (`NoLiteralOn`, `IsScalar`, `LiesOn`, `flipSigns`): a series without
  literals on a set, a scalar (a series without literals), and a series on an interface with given
  signs.
* **Derived rules** (`execute_execute`, `execute_add_of_noLiteralOn`,
  `execute_add_of_noLiteralOn'`, `isScalar_execute_of_liesOn`): staging with `τ = 0`; a summand
  without literals on the executed set is left alone; executing all the symbols of a series gives
  a scalar.

It uses the core's `TranscendentalSyntax.Sign` and `TranscendentalSyntax.Sign.flip`.
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)

universe u v

/-- **The rules of execution in one set of symbols** that the proofs of Paper III's Lemma 5.3
(LOG-048) for tight types and of the lemmas behind Theorem 5.84 (LOG-194) use, at main c907da17:
series `Ser` with a commutative sum (an instance argument), their literals (`HasLiteral`, a symbol
of `Sym` and a sign), the wires (`wire`) and execution on a set of symbols (`execute`). The axioms
are support, staging (X2) and independent parts (X3) of Lemma 2.6 (LOG-006), each with its source
in its docstring. -/
class OneSetExecution (Sym : outParam (Type u)) (Ser : Type v) [AddCommMonoid Ser] where
  /-- `HasLiteral σ a s`: a clause of `σ` has a literal with the symbol `a` and the sign `s`. -/
  HasLiteral : Ser → Sym → Sign → Prop
  /-- The empty series has no clause, hence no literal (Definition 2.5). -/
  not_hasLiteral_zero (a : Sym) (s : Sign) : ¬HasLiteral 0 a s
  /-- A literal of `σ + τ` is a literal of `σ` or of `τ`. -/
  hasLiteral_add {σ τ : Ser} {a : Sym} {s : Sign} :
    HasLiteral (σ + τ) a s → HasLiteral σ a s ∨ HasLiteral τ a s
  /-- The wire `[a^+(y), b^-(y)]` (Definition 2.7, LOG-007). -/
  wire : Sym → Sym → Ser
  /-- The literals of the wire `[a^+(y), b^-(y)]` are `a^+` and `b^-`. -/
  hasLiteral_wire {a b c : Sym} {s : Sign} :
    HasLiteral (wire a b) c s → (c = a ∧ s = .pos) ∨ (c = b ∧ s = .neg)
  /-- The execution `σ_R` of a series on a set `R` of symbols (Definition 2.5, LOG-005). -/
  execute : Set Sym → Ser → Ser
  /-- **Support**, from the step *Composition* of the proof of Theorem 2.8 (LOG-008): `σ_R` has
  no literal on `R`, and its other literals are literals of `σ`, with their symbols and signs. -/
  hasLiteral_execute {R : Set Sym} {σ : Ser} {a : Sym} {s : Sign} :
    HasLiteral (execute R σ) a s → a ∉ R ∧ HasLiteral σ a s
  /-- **Staging (X2)** of Lemma 2.6 (LOG-006), first part: `σ_∅ = σ`. -/
  execute_empty (σ : Ser) : execute ∅ σ = σ
  /-- **Staging (X2)** of Lemma 2.6 (LOG-006): `(σ_R + τ)_S = (σ + τ)_{R ∪ S}` when `τ` has no
  literal on `R`. -/
  execute_add_execute (R S : Set Sym) (σ τ : Ser) (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    execute S (execute R σ + τ) = execute (R ∪ S) (σ + τ)
  /-- **Independent parts (X3)** of Lemma 2.6 (LOG-006): `(σ + τ)_{R ∪ S} = σ_R + τ_S` when
  `R ∩ S = ∅`, `σ` has no literal on `S` and `τ` none on `R`. -/
  execute_union (R S : Set Sym) (σ τ : Ser) (hRS : Disjoint R S)
    (hσ : ∀ a ∈ S, ∀ s, ¬HasLiteral σ a s) (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    execute (R ∪ S) (σ + τ) = execute R σ + execute S τ

open OneSetExecution

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

/-! ## Words for literals -/

/-- `σ` has no literal on the set of symbols `A`. -/
def NoLiteralOn (σ : Ser) (A : Set Sym) : Prop :=
  ∀ a ∈ A, ∀ s, ¬HasLiteral σ a s

/-- A **scalar**: a series without literals. -/
def IsScalar (σ : Ser) : Prop :=
  ∀ (a : Sym) s, ¬HasLiteral σ a s

/-- `σ` **lies on the interface** `R` with the signs `t`: each of its literals has its symbol in
`R` and the sign that `t` gives it. With `t` the signs of the points of `R`, these are the
points of `R`; with the opposite signs, its tests. -/
def LiesOn (σ : Ser) (t : Sym → Sign) (R : Set Sym) : Prop :=
  ∀ a s, HasLiteral σ a s → a ∈ R ∧ s = t a

/-- The opposite signs: those of the tests when `t` gives those of the points. -/
def flipSigns (t : Sym → Sign) : Sym → Sign := fun a => (t a).flip

@[simp] theorem flipSigns_flipSigns (t : Sym → Sign) : flipSigns (flipSigns t) = t :=
  funext fun a => Sign.flip_flip (t a)

theorem noLiteralOn_zero (A : Set Sym) : NoLiteralOn (0 : Ser) A :=
  fun a _ s => not_hasLiteral_zero a s

theorem noLiteralOn_empty (σ : Ser) : NoLiteralOn σ (∅ : Set Sym) :=
  fun _ h => h.elim

theorem NoLiteralOn.mono {σ : Ser} {A B : Set Sym} (h : NoLiteralOn σ B) (hAB : A ⊆ B) :
    NoLiteralOn σ A :=
  fun a ha => h a (hAB ha)

theorem NoLiteralOn.add {σ τ : Ser} {A : Set Sym} (hσ : NoLiteralOn σ A)
    (hτ : NoLiteralOn τ A) : NoLiteralOn (σ + τ) A :=
  fun a ha s h => (hasLiteral_add h).elim (hσ a ha s) (hτ a ha s)

theorem NoLiteralOn.union {σ : Ser} {A B : Set Sym} (hA : NoLiteralOn σ A)
    (hB : NoLiteralOn σ B) : NoLiteralOn σ (A ∪ B) :=
  fun a ha => ha.elim (hA a) (hB a)

theorem isScalar_zero : IsScalar (0 : Ser) :=
  fun a s => not_hasLiteral_zero a s

theorem IsScalar.add {σ τ : Ser} (hσ : IsScalar σ) (hτ : IsScalar τ) : IsScalar (σ + τ) :=
  fun a s h => (hasLiteral_add h).elim (hσ a s) (hτ a s)

theorem IsScalar.noLiteralOn {σ : Ser} (h : IsScalar σ) (A : Set Sym) : NoLiteralOn σ A :=
  fun a _ s => h a s

theorem IsScalar.liesOn {σ : Ser} (h : IsScalar σ) (t : Sym → Sign) (R : Set Sym) :
    LiesOn σ t R :=
  fun a s ha => (h a s ha).elim

theorem liesOn_zero (t : Sym → Sign) (R : Set Sym) : LiesOn (0 : Ser) t R :=
  isScalar_zero.liesOn t R

theorem LiesOn.add {σ τ : Ser} {t : Sym → Sign} {R : Set Sym} (hσ : LiesOn σ t R)
    (hτ : LiesOn τ t R) : LiesOn (σ + τ) t R :=
  fun a s h => (hasLiteral_add h).elim (hσ a s) (hτ a s)

theorem LiesOn.mono {σ : Ser} {t : Sym → Sign} {R R' : Set Sym} (h : LiesOn σ t R)
    (hR : R ⊆ R') : LiesOn σ t R' :=
  fun a s ha => ⟨hR (h a s ha).1, (h a s ha).2⟩

/-- A literal of a series on `R` has its symbol in `R`. -/
theorem LiesOn.mem {σ : Ser} {t : Sym → Sign} {R : Set Sym} (h : LiesOn σ t R) {a : Sym}
    {s : Sign} (ha : HasLiteral σ a s) : a ∈ R :=
  (h a s ha).1

/-- A series on `R` has no literal on a set disjoint from `R`. -/
theorem LiesOn.noLiteralOn {σ : Ser} {t : Sym → Sign} {R A : Set Sym} (h : LiesOn σ t R)
    (hRA : Disjoint R A) : NoLiteralOn σ A :=
  fun a ha s hs => Set.disjoint_left.1 hRA (h a s hs).1 ha

/-- A series on `R` without literals on `A` lies on `R \ A`. -/
theorem LiesOn.diff {σ : Ser} {t : Sym → Sign} {R A : Set Sym} (h : LiesOn σ t R)
    (hA : NoLiteralOn σ A) : LiesOn σ t (R \ A) :=
  fun a s ha => ⟨⟨(h a s ha).1, fun haA => hA a haA s ha⟩, (h a s ha).2⟩

/-- A finite sum of series on `R` lies on `R`. -/
theorem liesOn_sum {ι : Type*} (b : Finset ι) {f : ι → Ser} {t : Sym → Sign} {R : Set Sym}
    (h : ∀ i ∈ b, LiesOn (f i) t R) : LiesOn (∑ i ∈ b, f i) t R := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa using liesOn_zero t R
  | insert j b hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j b)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A literal of the wire `[a^+(y), b^-(y)]`: on `a` with the sign `+`, or on `b` with `-`. -/
theorem liesOn_wire {a b : Sym} {t : Sym → Sign} {R : Set Sym} (ha : a ∈ R) (hb : b ∈ R)
    (hta : t a = .pos) (htb : t b = .neg) : LiesOn (wire a b : Ser) t R := by
  intro c s hc
  rcases hasLiteral_wire hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hta.symm⟩
  · exact ⟨hb, htb.symm⟩

/-! ## Derived rules of execution -/

/-- An execution has no literal on the executed set. -/
theorem noLiteralOn_execute (R : Set Sym) (σ : Ser) : NoLiteralOn (execute R σ) R :=
  fun _ ha _ h => (hasLiteral_execute h).1 ha

/-- An execution has no literal where the series has none. -/
theorem NoLiteralOn.execute {σ : Ser} {A : Set Sym} (h : NoLiteralOn σ A) (R : Set Sym) :
    NoLiteralOn (OneSetExecution.execute R σ) A :=
  fun a ha s hs => h a ha s (hasLiteral_execute hs).2

/-- An execution of a series on `R` lies on `R` without the executed symbols. -/
theorem LiesOn.execute {σ : Ser} {t : Sym → Sign} {R : Set Sym} (h : LiesOn σ t R)
    (A : Set Sym) : LiesOn (OneSetExecution.execute A σ) t (R \ A) :=
  fun a s ha => ⟨⟨(h a s (hasLiteral_execute ha).2).1, (hasLiteral_execute ha).1⟩,
    (h a s (hasLiteral_execute ha).2).2⟩

/-- **Executing part of an interface**: if `u` lies on `R` with the signs `t`, and every literal
of `x` has its symbol in `A`, whatever its sign, then `(u + x)_A` lies on `R \ A` with the signs
`t`. -/
theorem liesOn_execute_add {u x : Ser} {t : Sym → Sign} {R A : Set Sym} (hu : LiesOn u t R)
    (hx : ∀ a s, HasLiteral x a s → a ∈ A) : LiesOn (execute A (u + x)) t (R \ A) := by
  intro a e ha
  obtain ⟨haA, ha⟩ := hasLiteral_execute ha
  rcases hasLiteral_add ha with ha | ha
  · exact ⟨⟨(hu a e ha).1, haA⟩, (hu a e ha).2⟩
  · exact absurd (hx a e ha) haA

/-- Staging (X2) with `τ = 0`: executing `R` and then `S` is executing `R ∪ S`. -/
theorem execute_execute (R S : Set Sym) (σ : Ser) :
    execute S (execute R σ) = execute (R ∪ S) σ := by
  simpa using execute_add_execute R S σ 0 (noLiteralOn_zero R)

/-- A summand without literals on `S` is left alone by executing `S`: (X3) with `R = ∅` and
`σ_∅ = σ` (X2). -/
theorem execute_add_of_noLiteralOn (S : Set Sym) {σ : Ser} (τ : Ser)
    (hσ : NoLiteralOn σ S) : execute S (σ + τ) = σ + execute S τ := by
  simpa [execute_empty] using
    execute_union ∅ S σ τ (Set.empty_disjoint S) hσ (noLiteralOn_empty τ)

/-- The same, with the inert summand on the right. -/
theorem execute_add_of_noLiteralOn' (S : Set Sym) (σ : Ser) {τ : Ser}
    (hτ : NoLiteralOn τ S) : execute S (σ + τ) = execute S σ + τ := by
  rw [add_comm, execute_add_of_noLiteralOn S σ hτ, add_comm]

/-- **Executing every symbol of a series gives a scalar**: by support, the execution has no
literal on `R`, and its other literals would be literals of `σ` off `R`. So a test meets a point
of the same interface in a scalar. -/
theorem isScalar_execute {σ : Ser} {R : Set Sym} (h : ∀ a s, HasLiteral σ a s → a ∈ R) :
    IsScalar (execute R σ) :=
  fun a s ha => (hasLiteral_execute ha).1 (h a s (hasLiteral_execute ha).2)

/-- A test meets a point of the same interface in a scalar. -/
theorem isScalar_execute_add {u x : Ser} {t t' : Sym → Sign} {R : Set Sym} (hu : LiesOn u t R)
    (hx : LiesOn x t' R) : IsScalar (execute R (u + x)) :=
  isScalar_execute fun _ _ ha => (hasLiteral_add ha).elim (fun h => hu.mem h) (fun h => hx.mem h)

end Contraction.UniformPoints
