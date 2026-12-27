import Mathlib.Tactic.Abel
import TranscendentalSyntaxMathlib.ProofNets.FormulaSteps
import TranscendentalSyntaxMathlib.ProofNets.Linkings
import TranscendentalSyntaxMathlib.UniformPoints.Polars
import TranscendentalSyntaxMathlib.UniformPoints.Sequents

/-!
# Formulas interpreted by slack types

Paper III (Logic) at main 556a49f3, Section 8: Definition 8.13 (LOG-453, slack types over
`Kar(Cfg)`, their tensor and par) on formulas, and Definition 8.17 (LOG-457, interpretations and
uniform points) for unit-free multiplicative formulas, read in one set of symbols over any model of
the rules of `Execution.lean`, at any focus `q`. As in `Formulas.lean`, the leaves of a formula
are symbols, with the signs `s` of their points.

In a slack type the points and the tests need not be each other's polars: every point meets every
test in an accepted outcome, and nothing more. Paper III's proof of Theorem 8.29 (LOG-468) reads
the tensor and the par of Definition 8.13 in one set of symbols through Proposition 8.15(1) and
(4) (LOG-455): "the tests of a par are the products of tests, the points of a tensor are the
products of points, its tests are the maps from one factor to the dual of the other, and a series
is a point of a sequent exactly when, for each component and all tests of the other components,
the composite is a point of that component". These are the definitions here, with the sum of the
model in place of the product (in the model of the series at 1 under the product,
`Lists/AtOne/Cfg/Logic/ProductModel.lean`, the sum is the product).

* **Interpretations** (`SlackInterpretation`): a slack type at each leaf, on the interface of its
  symbol: points and tests on it, every point meeting every test in an accepted outcome.
* **Maps** (`mapsOn`): the series on two disjoint interfaces that carry, by execution, each
  member of a predicate on the first to a member of one on the second, and conversely. The
  composite of a map `z` with a point `u` of the first factor is `(u + z)_P`.
* **The type of a formula** (`SlackInterpretation.type`, `points`, `tests`): at `G ⊗ H` the
  points are the sums of points of `G` and `H`, and the tests the maps from `G` to `H*`; at
  `G ⅋ H` the tests are the sums of tests, and the points the maps from `G*` to `H`. For a formula
  with distinct leaves, the type is slack (`SlackInterpretation.meet`).
* **The type of a sequent** (`SlackInterpretation.seqTests`, `SlackInterpretation.seqPoints`):
  the tests are the sums of a test of each formula (`seqTestsOf`, in `Sequents.lean`); a point
  is a series on the leaves that, for each formula `F` and all tests of the others, executed on
  their leaves, gives a point of `F`, and, for the empty sequent, an accepted scalar. It does
  not depend on the order of the formulas (`seqPoints_perm`), a sequent of one formula has the
  points of the formula (`seqPoints_singleton`), and its points meet its tests in accepted
  outcomes (`meet_seqTests`). For distinct leaves these are the points of the par of the
  formulas (`seqPoints_eq_points_par`, in `SlackSoundness.lean`, by the par rule).
* **Tensors of leaves** (`SlackInterpretation.exists_eq_sum_of_mem_points`,
  `SlackInterpretation.sum_mem_seqTests_map_leaf`): a point of a formula without pars with
  distinct leaves is a sum of points of its leaves, and a sum of tests of leaves is a test of the
  sequent of those leaves.
* **The focus** (`SlackInterpretation.type_congr`, `SlackInterpretation.seqPoints_cons_congr`):
  two interpretations, at any two foci, with the same points and tests at the leaves give every
  formula the same type and every nonempty sequent the same points; only the points of the empty
  sequent depend on the focus (Paper III at main 53df42cb, the proof of Theorem 8.29 (LOG-468),
  item (2): "maps do not depend on the focus").
* **Uniform points** (`slackUniformPoints`): the points of the type of a sequent in every
  interpretation of a given class.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Formula.pars`, `Sequent.leaves`, `Sequent.leaves_cons`,
`Sequent.leaves_nil`, `Sequent.leaves_perm`, `Sequent.DistinctLeaves`,
`Sequent.distinctLeaves_cons` (from `ProofNets/`); `OneSetExecution`, `LiesOn`, `NoLiteralOn`,
`flipSigns`, `LiesOn.mono`, `LiesOn.mem`, `LiesOn.noLiteralOn`, `liesOn_execute_add`,
`execute_add_execute`, `execute_empty` (from `Execution.lean`); `liesOn_of_mem_add` (from
`Polars.lean`); `seqTestsOf`, `seqTestsOf_append`, `seqTestsOf_perm`, `liesOn_of_mem_seqTestsOf`
(from `Sequents.lean`).
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open OneSetExecution
open scoped Pointwise

universe u v

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

/-! ## Lists -/

/-- **Two ways to take an element out of a list up to order**: if `a, l` is `b, l'` up to order,
either `a = b` and `l` is `l'` up to order, or each of `l` and `l'` is the other's element followed
by a common rest. -/
theorem perm_cons_cases {α : Type*} {a b : α} {l l' : List α} (h : (a :: l).Perm (b :: l')) :
    (a = b ∧ l.Perm l') ∨ ∃ k, l.Perm (b :: k) ∧ l'.Perm (a :: k) := by
  classical
  by_cases hab : a = b
  · subst hab
    exact Or.inl ⟨rfl, h.cons_inv⟩
  · have hb : b ∈ l := by
      have := h.symm.subset (List.mem_cons.2 (Or.inl rfl) : b ∈ b :: l')
      rcases List.mem_cons.1 this with h' | h'
      · exact absurd h'.symm hab
      · exact h'
    refine Or.inr ⟨l.erase b, List.perm_cons_erase hb, ?_⟩
    have h1 : (b :: l').Perm (b :: a :: l.erase b) :=
      h.symm.trans (((List.perm_cons_erase hb).cons a).trans (List.Perm.swap b a _))
    exact h1.cons_inv

/-- **An element taken out of an append comes from one of its two parts**, with the rest of
that part beside the other part. -/
theorem perm_append_cons_cases {α : Type*} {a : α} {l₁ l₂ k : List α}
    (h : (l₁ ++ l₂).Perm (a :: k)) :
    (∃ k₁, l₁.Perm (a :: k₁) ∧ k.Perm (k₁ ++ l₂)) ∨
      ∃ k₂, l₂.Perm (a :: k₂) ∧ k.Perm (l₁ ++ k₂) := by
  classical
  have ha : a ∈ l₁ ++ l₂ := h.symm.subset (List.mem_cons.2 (Or.inl rfl))
  rcases List.mem_append.1 ha with ha | ha
  · refine Or.inl ⟨l₁.erase a, List.perm_cons_erase ha, ?_⟩
    have h1 : (a :: k).Perm (a :: (l₁.erase a ++ l₂)) :=
      h.symm.trans (((List.perm_cons_erase ha).append_right l₂))
    exact h1.cons_inv
  · refine Or.inr ⟨l₂.erase a, List.perm_cons_erase ha, ?_⟩
    have h1 : (a :: k).Perm (a :: (l₁ ++ l₂.erase a)) :=
      h.symm.trans (((List.perm_cons_erase ha).append_left l₁).trans List.perm_middle)
    exact h1.cons_inv

/-- A list of two elements taken apart up to order: either element comes first. -/
theorem perm_pair_cases {α : Type*} {a b c : α} {k : List α} (h : [a, b].Perm (c :: k)) :
    (c = a ∧ k = [b]) ∨ (c = b ∧ k = [a]) := by
  rcases perm_cons_cases h with ⟨rfl, h'⟩ | ⟨k', hk, hk'⟩
  · exact Or.inl ⟨rfl, (List.singleton_perm.1 h').symm⟩
  · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 (List.singleton_perm.1 hk)
    exact Or.inr ⟨rfl, List.perm_singleton.1 hk'⟩

/-! ## Literals -/

/-- `LiesOn` depends only on the signs on the interface. -/
theorem liesOn_congr {σ : Ser} {t t' : Sym → Sign} {R : Set Sym} (h : ∀ a ∈ R, t a = t' a) :
    LiesOn σ t R ↔ LiesOn σ t' R :=
  ⟨fun hσ a s' ha => ⟨(hσ a s' ha).1, (hσ a s' ha).2.trans (h a (hσ a s' ha).1)⟩,
    fun hσ a s' ha => ⟨(hσ a s' ha).1, (hσ a s' ha).2.trans (h a (hσ a s' ha).1).symm⟩⟩

/-- Executing `Q` beside a series whose literals all lie on `Q` leaves, of a series on `P ∪ Q`,
a series on `P`: `liesOn_execute_add` with `R = P ∪ Q` and `A = Q`. -/
theorem liesOn_execute_add_union {z x : Ser} {t : Sym → Sign} {P Q : Set Sym}
    (hz : LiesOn z t (P ∪ Q)) (hx : ∀ a s', HasLiteral x a s' → a ∈ Q) :
    LiesOn (execute Q (x + z)) t P := by
  rw [add_comm]
  exact (liesOn_execute_add hz hx).mono fun a ha => ha.1.resolve_right ha.2

/-! ## Interpretations by slack types -/

/-- **An interpretation by slack types**, read at the leaves (Paper III at main 556a49f3,
Definition 8.17 (LOG-457), for unit-free multiplicative formulas): a slack type at each symbol
`a`, on the interface `{a}` with the sign `s a`; its points lie on `{a}` with the sign `s a`, its
tests with the opposite sign, and every point meets every test in an outcome that the focus
accepts. In Paper III, the type of a leaf `α` is that of its atom, and the type of a leaf `α*` its
dual, renamed to the symbol of the leaf. -/
@[ext] structure SlackInterpretation (q : Ser → Prop) (s : Sym → Sign) where
  /-- The points of the type of a leaf. -/
  leafPoints : Sym → Set Ser
  /-- The tests of the type of a leaf. -/
  leafTests : Sym → Set Ser
  /-- The points of a leaf lie on it, with its sign. -/
  liesOn_leafPoints : ∀ a, ∀ u ∈ leafPoints a, LiesOn u s {a}
  /-- The tests of a leaf lie on it, with the opposite sign. -/
  liesOn_leafTests : ∀ a, ∀ x ∈ leafTests a, LiesOn x (flipSigns s) {a}
  /-- A point and a test of a leaf meet in an outcome that the focus accepts. -/
  meet_leaf : ∀ a, ∀ u ∈ leafPoints a, ∀ x ∈ leafTests a, q (execute {a} (u + x))

/-- **The maps** between two disjoint interfaces `P` and `Q`, with the signs `t` (Paper III at
main 556a49f3, Definition 8.13 (LOG-453), the predicate `C(A, B*)`): the series on `P ∪ Q` that
carry each member `u` of `U` to the member `(u + z)_P` of `V'` on `Q`, and each member `v` of `V`
to the member `(v + z)_Q` of `U'` on `P`. -/
def mapsOn (t : Sym → Sign) (P Q : Set Sym) (U V' V U' : Set Ser) : Set Ser :=
  {z | LiesOn z t (P ∪ Q) ∧ (∀ u ∈ U, execute P (u + z) ∈ V') ∧ ∀ v ∈ V, execute Q (v + z) ∈ U'}

namespace SlackInterpretation

variable [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign} (T : SlackInterpretation q s)

/-- **The type of a formula** (Paper III at main 556a49f3, Definition 8.13 (LOG-453)), for slack
types, read in one set of symbols: its points and its tests. A leaf has the type that `T` gives
it. The points of `G ⊗ H` are the sums of points of `G` and `H`, and its tests the maps from `G`
to `H*`; the tests of `G ⅋ H` are the sums of tests of `G` and `H`, and its points the maps from
`G*` to `H`, so that `G ⅋ H = (G* ⊗ H*)*`. -/
def type : Formula Sym → Set Ser × Set Ser
  | .leaf a => (T.leafPoints a, T.leafTests a)
  | .tensor G H =>
    ((type G).1 + (type H).1,
      mapsOn (flipSigns s) ↑G.leaves ↑H.leaves (type G).1 (type H).2 (type H).1 (type G).2)
  | .par G H =>
    (mapsOn s ↑G.leaves ↑H.leaves (type G).2 (type H).1 (type H).2 (type G).1,
      (type G).2 + (type H).2)

/-- The points of the type of a formula. -/
def points (F : Formula Sym) : Set Ser := (T.type F).1

/-- The tests of the type of a formula. -/
def tests (F : Formula Sym) : Set Ser := (T.type F).2

theorem points_leaf (a : Sym) : T.points (.leaf a) = T.leafPoints a := rfl

theorem tests_leaf (a : Sym) : T.tests (.leaf a) = T.leafTests a := rfl

theorem points_tensor (G H : Formula Sym) :
    T.points (.tensor G H) = T.points G + T.points H := rfl

theorem tests_tensor (G H : Formula Sym) :
    T.tests (.tensor G H) =
      mapsOn (flipSigns s) ↑G.leaves ↑H.leaves (T.points G) (T.tests H) (T.points H)
        (T.tests G) := rfl

theorem points_par (G H : Formula Sym) :
    T.points (.par G H) =
      mapsOn s ↑G.leaves ↑H.leaves (T.tests G) (T.points H) (T.tests H) (T.points G) := rfl

theorem tests_par (G H : Formula Sym) : T.tests (.par G H) = T.tests G + T.tests H := rfl

/-- The points of a formula lie on its leaves, with the signs `s`, and its tests with the
opposite signs. -/
theorem liesOn_points_tests : ∀ F : Formula Sym,
    (∀ u ∈ T.points F, LiesOn u s ↑F.leaves) ∧
      ∀ x ∈ T.tests F, LiesOn x (flipSigns s) ↑F.leaves
  | .leaf a => by
    rw [Formula.leaves, Finset.coe_singleton]
    exact ⟨T.liesOn_leafPoints a, T.liesOn_leafTests a⟩
  | .tensor G H => by
    rw [Formula.leaves, Finset.coe_union]
    exact ⟨liesOn_of_mem_add (liesOn_points_tests G).1 (liesOn_points_tests H).1,
      fun x hx => hx.1⟩
  | .par G H => by
    rw [Formula.leaves, Finset.coe_union]
    exact ⟨fun u hu => hu.1,
      liesOn_of_mem_add (liesOn_points_tests G).2 (liesOn_points_tests H).2⟩

theorem liesOn_of_mem_points {F : Formula Sym} {u : Ser} (hu : u ∈ T.points F) :
    LiesOn u s ↑F.leaves :=
  (T.liesOn_points_tests F).1 u hu

theorem liesOn_of_mem_tests {F : Formula Sym} {x : Ser} (hx : x ∈ T.tests F) :
    LiesOn x (flipSigns s) ↑F.leaves :=
  (T.liesOn_points_tests F).2 x hx

/-- **The type of a formula is slack** (Paper III at main 556a49f3, Proposition 8.15 (LOG-455),
item (1), the types): for a formula with distinct leaves, a point and a test meet in an outcome
that the focus accepts. At a tensor, a test `z` meets `u + v` in the test `(u + z)_G` of `H`
against `v`, by staging; dually at a par. -/
theorem meet : ∀ {F : Formula Sym}, F.DistinctLeaves → ∀ u ∈ T.points F, ∀ x ∈ T.tests F,
    q (execute ↑F.leaves (u + x))
  | .leaf a, _, u, hu, x, hx => by
    rw [Formula.leaves, Finset.coe_singleton]
    exact T.meet_leaf a u hu x hx
  | .tensor G H, ⟨_, hH, hGH⟩, _, ⟨u, hu, v, hv, rfl⟩, z, hz => by
    have hvG : NoLiteralOn v ↑G.leaves :=
      (T.liesOn_of_mem_points hv).noLiteralOn (Finset.disjoint_coe.2 hGH.symm)
    rw [Formula.leaves, Finset.coe_union, show u + v + z = (u + z) + v by abel,
      ← execute_add_execute _ _ _ _ hvG, add_comm (execute _ _) v]
    exact meet hH v hv _ (hz.2.1 u hu)
  | .par G H, ⟨_, hH, hGH⟩, z, hz, _, ⟨x, hx, y, hy, rfl⟩ => by
    have hyG : NoLiteralOn y ↑G.leaves :=
      (T.liesOn_of_mem_tests hy).noLiteralOn (Finset.disjoint_coe.2 hGH.symm)
    rw [Formula.leaves, Finset.coe_union, show z + (x + y) = (x + z) + y by abel,
      ← execute_add_execute _ _ _ _ hyG]
    exact meet hH _ (hz.2.1 x hx) y hy

/-! ### Sequents -/

/-- The tests of a sequent, the par of its formulas: the sums of a test of each formula
(`seqTestsOf` of `Sequents.lean`, for the tests of the types of the formulas). -/
def seqTests (Γ : List (Formula Sym)) : Set Ser :=
  seqTestsOf T.tests Γ

/-- **The points of a sequent** (Paper III at main 556a49f3, the proof of Theorem 8.29
(LOG-468), from Proposition 8.15(1) and (4)): the series on its leaves that, for each formula `F`
and all tests of the other formulas, executed on their leaves, give a point of `F`; for the empty
sequent, the scalars that the focus accepts. The formula is taken out up to the order of the
others. -/
def seqPoints (Γ : List (Formula Sym)) : Set Ser :=
  {z | LiesOn z s ↑(Sequent.leaves Γ) ∧ (Γ = [] → q z) ∧
    ∀ F Δ, Γ.Perm (F :: Δ) → ∀ x ∈ T.seqTests Δ,
      execute ↑(Sequent.leaves Δ) (x + z) ∈ T.points F}

@[simp] theorem seqTests_nil : T.seqTests [] = 0 := rfl

@[simp] theorem seqTests_cons (G : Formula Sym) (Γ : List (Formula Sym)) :
    T.seqTests (G :: Γ) = T.tests G + T.seqTests Γ := rfl

theorem seqTests_append (Γ Δ : List (Formula Sym)) :
    T.seqTests (Γ ++ Δ) = T.seqTests Γ + T.seqTests Δ :=
  seqTestsOf_append T.tests Γ Δ

theorem seqTests_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) :
    T.seqTests Γ = T.seqTests Δ :=
  seqTestsOf_perm T.tests h

theorem liesOn_of_mem_seqTests {Γ : List (Formula Sym)} {x : Ser} (hx : x ∈ T.seqTests Γ) :
    LiesOn x (flipSigns s) ↑(Sequent.leaves Γ) :=
  liesOn_of_mem_seqTestsOf (fun _ _ h => T.liesOn_of_mem_tests h) hx

/-- A point of a formula has no literal off its leaves. -/
theorem noLiteralOn_of_mem_points {F : Formula Sym} {u : Ser} (hu : u ∈ T.points F)
    {X : Finset Sym} (h : Disjoint F.leaves X) : NoLiteralOn u ↑X :=
  (T.liesOn_of_mem_points hu).noLiteralOn (Finset.disjoint_coe.2 h)

/-- A test of a formula has no literal off its leaves. -/
theorem noLiteralOn_of_mem_tests {F : Formula Sym} {x : Ser} (hx : x ∈ T.tests F)
    {X : Finset Sym} (h : Disjoint F.leaves X) : NoLiteralOn x ↑X :=
  (T.liesOn_of_mem_tests hx).noLiteralOn (Finset.disjoint_coe.2 h)

/-- A test of a sequent has no literal off its leaves. -/
theorem noLiteralOn_of_mem_seqTests {Γ : List (Formula Sym)} {x : Ser} (hx : x ∈ T.seqTests Γ)
    {X : Finset Sym} (h : Disjoint (Sequent.leaves Γ) X) : NoLiteralOn x ↑X :=
  (T.liesOn_of_mem_seqTests hx).noLiteralOn (Finset.disjoint_coe.2 h)

/-- The literals of a test of a sequent are on its leaves. -/
theorem mem_of_hasLiteral_seqTests {Γ : List (Formula Sym)} {x : Ser} (hx : x ∈ T.seqTests Γ)
    {a : Sym} {s' : Sign} (ha : HasLiteral x a s') : a ∈ (↑(Sequent.leaves Γ) : Set Sym) :=
  (T.liesOn_of_mem_seqTests hx).mem ha

/-- The condition at one formula does not depend on the order of the others. -/
theorem seqCondition_perm {Δ Δ' : List (Formula Sym)} (h : Δ.Perm Δ') (z : Ser)
    (P : Set Ser) :
    (∀ x ∈ T.seqTests Δ, execute ↑(Sequent.leaves Δ) (x + z) ∈ P) ↔
      ∀ x ∈ T.seqTests Δ', execute ↑(Sequent.leaves Δ') (x + z) ∈ P := by
  rw [T.seqTests_perm h, Sequent.leaves_perm h]

theorem mem_seqPoints {Γ : List (Formula Sym)} {z : Ser} :
    z ∈ T.seqPoints Γ ↔ LiesOn z s ↑(Sequent.leaves Γ) ∧ (Γ = [] → q z) ∧
      ∀ F Δ, Γ.Perm (F :: Δ) → ∀ x ∈ T.seqTests Δ,
        execute ↑(Sequent.leaves Δ) (x + z) ∈ T.points F :=
  Iff.rfl

/-- **The points of a sequent do not depend on the order of its formulas.** -/
theorem seqPoints_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) :
    T.seqPoints Γ = T.seqPoints Δ := by
  have hnil : Γ = [] ↔ Δ = [] :=
    ⟨fun hΓ => List.nil_perm.1 (hΓ ▸ h), fun hΔ => List.perm_nil.1 (hΔ ▸ h)⟩
  ext z
  simp only [mem_seqPoints, Sequent.leaves_perm h, hnil]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h' F Δ' hΔ' => h' F Δ' (h.trans hΔ'),
    fun h' F Δ' hΔ' => h' F Δ' (h.symm.trans hΔ')⟩)

/-- A point of a sequent with the formula `F` taken out at the front. -/
theorem seqPoints_cons_cond {F : Formula Sym} {Γ : List (Formula Sym)} {z : Ser}
    (hz : z ∈ T.seqPoints (F :: Γ)) :
    ∀ x ∈ T.seqTests Γ, execute ↑(Sequent.leaves Γ) (x + z) ∈ T.points F :=
  hz.2.2 F Γ (List.Perm.refl _)

/-- **A sequent of one formula has the points of the formula.** -/
theorem seqPoints_singleton (F : Formula Sym) : T.seqPoints [F] = T.points F := by
  ext z
  constructor
  · intro hz
    have h := T.seqPoints_cons_cond hz 0 (by rw [seqTests_nil]; exact Set.zero_mem_zero)
    rwa [Sequent.leaves_nil, Finset.coe_empty, execute_empty, zero_add] at h
  · intro hz
    refine ⟨?_, fun h => absurd h (List.cons_ne_nil F []), fun F' Δ hΔ x hx => ?_⟩
    · rw [Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty]
      exact T.liesOn_of_mem_points hz
    · have hlen : Δ.length = 0 := by
        have := hΔ.length_eq
        simp only [List.length_cons, List.length_nil] at this
        omega
      obtain rfl : Δ = [] := List.eq_nil_of_length_eq_zero hlen
      obtain rfl : F = F' := List.singleton_perm_singleton.1 hΔ
      rw [seqTests_nil, Set.mem_zero] at hx
      rw [hx, Sequent.leaves_nil, Finset.coe_empty, execute_empty, zero_add]
      exact hz

/-- A point of a sequent has no literal off its leaves. -/
theorem noLiteralOn_of_mem_seqPoints {Γ : List (Formula Sym)} {z : Ser}
    (hz : z ∈ T.seqPoints Γ) {X : Finset Sym} (h : Disjoint (Sequent.leaves Γ) X) :
    NoLiteralOn z ↑X :=
  hz.1.noLiteralOn (Finset.disjoint_coe.2 h)

/-- **The empty sequent has the accepted scalars as its points** (Paper III at main 556a49f3,
Theorem 8.20 (LOG-460), item (2): the nullary mix rule, read as a scalar `m₀`, gives a point of
the empty sequent exactly when the focus accepts `m₀`). -/
theorem seqPoints_nil : T.seqPoints [] = {z | IsScalar z ∧ q z} := by
  ext z
  refine ⟨fun hz => ⟨fun a s' ha => ?_, hz.2.1 rfl⟩,
    fun hz => ⟨fun a s' ha => absurd ha (hz.1 a s'), fun _ => hz.2,
      fun F Δ h => absurd h.length_eq (by simp)⟩⟩
  have h := (hz.1 a s' ha).1
  rw [Sequent.leaves_nil, Finset.coe_empty] at h
  exact h

/-- A point of the empty sequent is a scalar. -/
theorem isScalar_of_mem_seqPoints_nil {z : Ser} (hz : z ∈ T.seqPoints []) : IsScalar z := by
  rw [seqPoints_nil] at hz
  exact hz.1

/-- **A point of a sequent meets each of its tests in an accepted outcome** (Paper III at main
556a49f3, Proposition 8.15 (LOG-455), item (1)): executing the other formulas gives a point of the
first, which meets its test in an accepted outcome, by staging. -/
theorem meet_seqTests : ∀ {Γ : List (Formula Sym)}, Sequent.DistinctLeaves Γ →
    ∀ z ∈ T.seqPoints Γ, ∀ x ∈ T.seqTests Γ, q (execute ↑(Sequent.leaves Γ) (x + z))
  | [], _, z, hz, x, hx => by
    rw [seqTests_nil, Set.mem_zero] at hx
    rw [hx, Sequent.leaves_nil, Finset.coe_empty, execute_empty, zero_add]
    exact hz.2.1 rfl
  | F :: Γ, hΓ, z, hz, _, ⟨x, hx, y, hy, rfl⟩ => by
    obtain ⟨hF, hd, _⟩ := Sequent.distinctLeaves_cons.1 hΓ
    have hxΓ : NoLiteralOn x ↑(Sequent.leaves Γ) :=
      (T.liesOn_of_mem_tests hx).noLiteralOn (Finset.disjoint_coe.2 hd)
    have h := T.meet hF _ (T.seqPoints_cons_cond hz y hy) x hx
    rw [execute_add_execute _ _ _ _ hxΓ, show y + z + x = x + y + z by abel,
      Set.union_comm, ← Finset.coe_union, ← Sequent.leaves_cons] at h
    exact h

/-! ### Tensors of leaves and sequents of leaves -/

/-- **A point of a formula without pars** with distinct leaves is a sum of points of its leaves,
one at each leaf. -/
theorem exists_eq_sum_of_mem_points : ∀ {G : Formula Sym}, G.pars = 0 → G.DistinctLeaves →
    ∀ {u : Ser}, u ∈ T.points G →
      ∃ f : Sym → Ser, (∀ b ∈ G.leaves, f b ∈ T.leafPoints b) ∧ u = ∑ b ∈ G.leaves, f b
  | .leaf b, _, _, u, hu =>
    ⟨fun _ => u, fun b' hb' => by rw [Finset.mem_singleton.1 hb']; exact hu,
      (Finset.sum_singleton (fun _ => u) b).symm⟩
  | .tensor G H, hp, hd, _, hu => by
    obtain ⟨hG, hH⟩ : G.pars = 0 ∧ H.pars = 0 := by
      simp only [Formula.pars] at hp
      omega
    obtain ⟨hdG, hdH, hGH⟩ := hd
    rw [points_tensor] at hu
    obtain ⟨v, hv, w, hw, rfl⟩ := hu
    obtain ⟨f, hf, rfl⟩ := exists_eq_sum_of_mem_points hG hdG hv
    obtain ⟨f', hf', rfl⟩ := exists_eq_sum_of_mem_points hH hdH hw
    refine ⟨fun b => if b ∈ G.leaves then f b else f' b, fun b hb => ?_, ?_⟩
    · rcases Finset.mem_union.1 hb with hb | hb
      · simp only [ite_eq_left hb]
        exact hf b hb
      · simp only [ite_eq_right (Finset.disjoint_right.1 hGH hb)]
        exact hf' b hb
    · rw [Formula.leaves, Finset.sum_union hGH]
      congr 1
      · exact Finset.sum_congr rfl fun b hb => (ite_eq_left hb).symm
      · exact Finset.sum_congr rfl fun b hb =>
          (ite_eq_right (Finset.disjoint_right.1 hGH hb)).symm
  | .par G H, hp, _, _, _ => by
    simp only [Formula.pars] at hp
    omega

/-- **A test of a sequent of leaves**: a sum of tests of leaves, one at each, is a test of the
sequent of those leaves. -/
theorem sum_mem_seqTests_map_leaf (f : Sym → Ser) :
    ∀ {l : List Sym}, (∀ a ∈ l, f a ∈ T.leafTests a) →
      (l.map f).sum ∈ T.seqTests (l.map Formula.leaf)
  | [], _ => by
    rw [List.map_nil, List.map_nil, List.sum_nil, seqTests_nil]
    exact Set.zero_mem_zero
  | a :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, seqTests_cons]
    exact Set.add_mem_add (h a (List.mem_cons.2 (Or.inl rfl)))
      (sum_mem_seqTests_map_leaf f fun b hb => h b (List.mem_cons.2 (Or.inr hb)))

end SlackInterpretation

/-! ## The focus -/

namespace SlackInterpretation

variable [DecidableEq Sym] {s : Sym → Sign} {q q' : Ser → Prop}

/-- **The types of the formulas do not depend on the focus** (Paper III at main 53df42cb, the
proof of Theorem 8.29 (LOG-468), item (2): "maps do not depend on the focus"): two
interpretations, at any two foci, with the same points and tests at the leaves give every formula
the same points and tests. -/
theorem type_congr {T : SlackInterpretation q s} {T' : SlackInterpretation q' s}
    (hp : T.leafPoints = T'.leafPoints) (ht : T.leafTests = T'.leafTests) :
    ∀ F : Formula Sym, T.type F = T'.type F
  | .leaf a => by simp only [type, hp, ht]
  | .tensor G H => by simp only [type, type_congr hp ht G, type_congr hp ht H]
  | .par G H => by simp only [type, type_congr hp ht G, type_congr hp ht H]

/-- **The points of a nonempty sequent do not depend on the focus**: two interpretations, at any
two foci, with the same points and tests at the leaves have the same points of every nonempty
sequent, as only the points of the empty sequent are asked to be accepted by the focus. -/
theorem seqPoints_cons_congr {T : SlackInterpretation q s} {T' : SlackInterpretation q' s}
    (hp : T.leafPoints = T'.leafPoints) (ht : T.leafTests = T'.leafTests) (G : Formula Sym)
    (Γ : List (Formula Sym)) : T.seqPoints (G :: Γ) = T'.seqPoints (G :: Γ) := by
  have hpts : T.points = T'.points := funext fun F => congrArg Prod.fst (type_congr hp ht F)
  have htst : T.seqTests = T'.seqTests := funext fun Δ => by
    show seqTestsOf T.tests Δ = seqTestsOf T'.tests Δ
    rw [show T.tests = T'.tests from funext fun F => congrArg Prod.snd (type_congr hp ht F)]
  ext z
  constructor
  · rintro ⟨hl, -, hz⟩
    rw [hpts, htst] at hz
    exact ⟨hl, fun h => absurd h (List.cons_ne_nil G Γ), hz⟩
  · rintro ⟨hl, -, hz⟩
    rw [← hpts, ← htst] at hz
    exact ⟨hl, fun h => absurd h (List.cons_ne_nil G Γ), hz⟩

end SlackInterpretation

/-- **The uniform points** of a sequent (Paper III at main 556a49f3, Definition 8.17 (LOG-457)),
for a class `I` of interpretations by slack types: the series that are points of its type in every
interpretation of `I`. -/
def slackUniformPoints [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign}
    (I : Set (SlackInterpretation q s)) (Γ : List (Formula Sym)) : Set Ser :=
  {z | ∀ T ∈ I, z ∈ T.seqPoints Γ}

end Contraction.UniformPoints
