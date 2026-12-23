import TranscendentalSyntaxMathlib.ProofNets.Linkings
import TranscendentalSyntaxMathlib.UniformPoints.Polars

/-!
# Formulas interpreted by tight types

Paper III (Logic) at main c907da17, Section 4, Definition 4.9 (LOG-036) for tight types (the type
of a formula), Section 5, the paragraph "Formulas and proofs" (the series of a linking) and
Definition 5.1 (LOG-046, interpretations and uniform points), read in one set of symbols over any
model of the rules of `Execution.lean`, at any focus `q`. The leaves of a formula are symbols, with
the signs `s` of their points: `+` at a leaf `α`, `-` at a leaf `α*`.

* **Interpretations** (`Interpretation`): a tight type at each leaf, on the interface of its symbol.
  Paper III's interpretation assigns a tight type to each atom, on one symbol with the sign `+`;
  a leaf `α` stands for the type of `α`, and a leaf `α*` for its dual, relabelled to the symbol of
  the leaf. Every theorem here uses only the tight types that the leaves get, and Lemma 5.3 uses,
  at an axiom, that a wire carries the tests of its leaf `α*` to points of its leaf `α`
  (`Interpretation.Snake`, in `Soundness.lean`), which the identity law gives in Paper III.
* **The type of a formula** (`Interpretation.type`, `Interpretation.points`,
  `Interpretation.tests`): at `G ⊗ H` the points are the closure of the sums of points of `G` and
  `H`, and the tests their polar; dually at `G ⅋ H`. The types are tight
  (`Interpretation.isTight`).
* **The type of a sequent** (`Interpretation.seqTests`, `Interpretation.seqPoints`): the par of its
  formulas, with the sums of their tests as tests; it does not depend on their order
  (`Interpretation.seqPoints_perm`), and a sequent of one formula has the points of the formula
  (`Interpretation.seqPoints_singleton`).
* **Uniform points** (`uniformPoints`): the points of the type of a formula in every
  interpretation of a given class.
* **The series of a linking** (`linkSeries`): the sum of the wires `[i^+(y), j^-(y)]` of its pairs
  `(i, j)`.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Sequent.leaves`, `Sequent.leaves_cons`, `Sequent.leaves_nil`, `Sequent.leaves_append`,
`Sequent.leaves_perm` (from `ProofNets/`); `OneSetExecution`, `LiesOn`, `flipSigns`,
`flipSigns_flipSigns`, `liesOn_zero`, `liesOn_sum`, `liesOn_wire`, `LiesOn.mono` (from
`Execution.lean`); `polarOn`, `closureOn`, `IsTight`, `polarOn_closureOn`, `liesOn_of_mem_add`
(from `Polars.lean`).
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open OneSetExecution
open scoped Pointwise

universe u v

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

/-- **An interpretation by tight types**, read at the leaves (Paper III at main c907da17,
Definition 5.1 (LOG-046)): a tight type at each symbol `a`, on the interface `{a}` with the sign
`s a`. In Paper III, the type of a leaf `α` is that of its atom, and the type of a leaf `α*` its
dual, relabelled. -/
structure Interpretation (q : Ser → Prop) (s : Sym → Sign) where
  /-- The points of the type of a leaf. -/
  leafPoints : Sym → Set Ser
  /-- The tests of the type of a leaf. -/
  leafTests : Sym → Set Ser
  /-- The type of each leaf is tight. -/
  isTight_leaf : ∀ a, IsTight q s {a} (leafPoints a) (leafTests a)

/-- **The series of a linking** (Paper III at main c907da17, Section 5, the paragraph "Formulas
and proofs"): the sum of the wires `[i^+(y), j^-(y)]` of its pairs `(i, j)`, of a leaf `α` and a
leaf `α*`. -/
def linkSeries (L : Finset (Sym × Sym)) : Ser :=
  ∑ p ∈ L, wire p.1 p.2

theorem linkSeries_union [DecidableEq Sym] {L L' : Finset (Sym × Sym)} (h : Disjoint L L') :
    (linkSeries (L ∪ L') : Ser) = linkSeries L + linkSeries L' :=
  Finset.sum_union h

theorem linkSeries_singleton (p : Sym × Sym) : (linkSeries {p} : Ser) = wire p.1 p.2 :=
  Finset.sum_singleton _ _

/-- The series of a linking lies on the leaves of its pairs, with the sign `+` at the first ends
and `-` at the second. -/
theorem liesOn_linkSeries {s : Sym → Sign} {X : Set Sym} {L : Finset (Sym × Sym)}
    (h : ∀ p ∈ L, p.1 ∈ X ∧ p.2 ∈ X ∧ s p.1 = .pos ∧ s p.2 = .neg) :
    LiesOn (linkSeries L : Ser) s X :=
  liesOn_sum L fun p hp => liesOn_wire (h p hp).1 (h p hp).2.1 (h p hp).2.2.1 (h p hp).2.2.2

namespace Interpretation

variable [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign} (T : Interpretation q s)

/-- **The type of a formula** (Paper III at main c907da17, Definition 4.9 (LOG-036)), for tight
types, read in one set of symbols: its points and its tests. A leaf has the type that `T` gives
it. The points of `G ⊗ H` are the closure of the sums of points of `G` and `H`, and its tests their
polar; dually, the tests of `G ⅋ H` are the closure of the sums of tests of `G` and `H`, and its
points their polar. -/
def type : Formula Sym → Set Ser × Set Ser
  | .leaf a => (T.leafPoints a, T.leafTests a)
  | .tensor G H =>
    (closureOn q s ↑(G.leaves ∪ H.leaves) ((type G).1 + (type H).1),
      polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) ((type G).1 + (type H).1))
  | .par G H =>
    (polarOn q s ↑(G.leaves ∪ H.leaves) ((type G).2 + (type H).2),
      closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) ((type G).2 + (type H).2))

/-- The points of the type of a formula. -/
def points (F : Formula Sym) : Set Ser := (T.type F).1

/-- The tests of the type of a formula. -/
def tests (F : Formula Sym) : Set Ser := (T.type F).2

theorem points_leaf (a : Sym) : T.points (.leaf a) = T.leafPoints a := rfl

theorem tests_leaf (a : Sym) : T.tests (.leaf a) = T.leafTests a := rfl

theorem points_tensor (G H : Formula Sym) :
    T.points (.tensor G H) =
      closureOn q s ↑(G.leaves ∪ H.leaves) (T.points G + T.points H) := rfl

theorem tests_tensor (G H : Formula Sym) :
    T.tests (.tensor G H) =
      polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (T.points G + T.points H) := rfl

theorem points_par (G H : Formula Sym) :
    T.points (.par G H) = polarOn q s ↑(G.leaves ∪ H.leaves) (T.tests G + T.tests H) := rfl

theorem tests_par (G H : Formula Sym) :
    T.tests (.par G H) =
      closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) (T.tests G + T.tests H) := rfl

theorem liesOn_of_mem_points {F : Formula Sym} {u : Ser} (hu : u ∈ T.points F) :
    LiesOn u s ↑F.leaves := by
  cases F with
  | leaf a =>
    rw [Formula.leaves, Finset.coe_singleton]
    exact (T.isTight_leaf a).liesOn_points u hu
  | tensor G H => exact hu.1
  | par G H => exact hu.1

theorem liesOn_of_mem_tests {F : Formula Sym} {x : Ser} (hx : x ∈ T.tests F) :
    LiesOn x (flipSigns s) ↑F.leaves := by
  cases F with
  | leaf a =>
    rw [Formula.leaves, Finset.coe_singleton]
    exact (T.isTight_leaf a).liesOn_tests x hx
  | tensor G H => exact hx.1
  | par G H => exact hx.1

theorem liesOn_of_mem_add_points {G H : Formula Sym} :
    ∀ u ∈ T.points G + T.points H, LiesOn u s ↑(G.leaves ∪ H.leaves) := by
  rw [Finset.coe_union]
  exact liesOn_of_mem_add (fun u hu => T.liesOn_of_mem_points hu)
    (fun u hu => T.liesOn_of_mem_points hu)

theorem liesOn_of_mem_add_tests {G H : Formula Sym} :
    ∀ x ∈ T.tests G + T.tests H, LiesOn x (flipSigns s) ↑(G.leaves ∪ H.leaves) := by
  rw [Finset.coe_union]
  exact liesOn_of_mem_add (fun x hx => T.liesOn_of_mem_tests hx)
    (fun x hx => T.liesOn_of_mem_tests hx)

/-- **The types of formulas are tight**, on the side of the tests. -/
theorem tests_eq_polarOn (F : Formula Sym) :
    T.tests F = polarOn q (flipSigns s) ↑F.leaves (T.points F) := by
  cases F with
  | leaf a =>
    rw [Formula.leaves, Finset.coe_singleton]
    exact (T.isTight_leaf a).1
  | tensor G H =>
    rw [tests_tensor, points_tensor, Formula.leaves, polarOn_closureOn T.liesOn_of_mem_add_points]
  | par G H => rw [tests_par, points_par, Formula.leaves, closureOn, flipSigns_flipSigns]

/-- **The types of formulas are tight**, on the side of the points. -/
theorem points_eq_polarOn (F : Formula Sym) :
    T.points F = polarOn q s ↑F.leaves (T.tests F) := by
  cases F with
  | leaf a =>
    rw [Formula.leaves, Finset.coe_singleton]
    exact (T.isTight_leaf a).2
  | tensor G H =>
    rw [tests_tensor, points_tensor, Formula.leaves, closureOn]
  | par G H =>
    have := polarOn_closureOn (q := q) (t := flipSigns s) (R := ↑(G.leaves ∪ H.leaves))
      T.liesOn_of_mem_add_tests
    rw [flipSigns_flipSigns] at this
    rw [tests_par, points_par, Formula.leaves, this]

/-- **The type of a formula is tight** (Paper III at main c907da17, Theorem 4.10 (LOG-037), for
tight types). -/
theorem isTight (F : Formula Sym) : IsTight q s ↑F.leaves (T.points F) (T.tests F) :=
  ⟨T.tests_eq_polarOn F, T.points_eq_polarOn F⟩

/-! ### Sequents -/

/-- The tests of a sequent, the par of its formulas: the sums of a test of each formula. -/
def seqTests : List (Formula Sym) → Set Ser
  | [] => 0
  | G :: Γ => T.tests G + seqTests Γ

/-- The points of a sequent: the polar of its tests, on its leaves. -/
def seqPoints (Γ : List (Formula Sym)) : Set Ser :=
  polarOn q s ↑(Sequent.leaves Γ) (T.seqTests Γ)

@[simp] theorem seqTests_nil : T.seqTests [] = 0 := rfl

@[simp] theorem seqTests_cons (G : Formula Sym) (Γ : List (Formula Sym)) :
    T.seqTests (G :: Γ) = T.tests G + T.seqTests Γ := rfl

theorem seqTests_append :
    ∀ (Γ Δ : List (Formula Sym)), T.seqTests (Γ ++ Δ) = T.seqTests Γ + T.seqTests Δ
  | [], Δ => by simp
  | G :: Γ, Δ => by simp [seqTests_append Γ Δ, add_assoc]

theorem seqTests_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) :
    T.seqTests Γ = T.seqTests Δ := by
  induction h with
  | nil => rfl
  | cons G _ ih => simp [ih]
  | swap G H Γ => simp [add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem seqPoints_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) :
    T.seqPoints Γ = T.seqPoints Δ := by
  rw [seqPoints, seqPoints, Sequent.leaves_perm h, T.seqTests_perm h]

theorem liesOn_of_mem_seqTests :
    ∀ {Γ : List (Formula Sym)} {x : Ser},
    x ∈ T.seqTests Γ → LiesOn x (flipSigns s) ↑(Sequent.leaves Γ)
  | [], x, hx => by
    rw [seqTests_nil, Set.mem_zero] at hx
    rw [hx]
    exact liesOn_zero _ _
  | G :: Γ, _, hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [Sequent.leaves_cons, Finset.coe_union]
    exact ((T.liesOn_of_mem_tests ha).mono Set.subset_union_left).add
      ((liesOn_of_mem_seqTests hb).mono Set.subset_union_right)

/-- The points of a sequent of one formula are those of the formula. -/
theorem seqPoints_singleton (F : Formula Sym) : T.seqPoints [F] = T.points F := by
  rw [seqPoints, Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty, seqTests_cons,
    seqTests_nil, add_zero, T.points_eq_polarOn]

end Interpretation

/-- **The uniform points** of a formula (Paper III at main c907da17, Definition 5.1 (LOG-046)), for
a class `I` of interpretations by tight types: the series that are points of its type in every
interpretation of `I`. -/
def uniformPoints [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign}
    (I : Set (Interpretation q s)) (F : Formula Sym) : Set Ser :=
  {u | ∀ T ∈ I, u ∈ T.points F}

end Contraction.UniformPoints
