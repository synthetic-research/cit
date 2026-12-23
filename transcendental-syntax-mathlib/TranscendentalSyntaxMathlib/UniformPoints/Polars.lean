import Mathlib.Algebra.Group.Pointwise.Set.Basic
import TranscendentalSyntaxMathlib.UniformPoints.Execution

/-!
# Polars, closure and tight types on interfaces

Paper III (Logic) at main c907da17, Section 3.2, the polars before Lemma 3.4 (LOG-017) and
Lemma 3.4(2) itself, Definition 4.1 (LOG-028, tight types), and Theorem 4.10 (LOG-037), item (1),
the tensor and the par of tight types, read in one set of symbols over any model of the rules of
`Execution.lean`, at any focus `q`, a predicate on series. An interface is a set `R` of symbols
with a sign at each, given by a function `t` from symbols to signs; its points are the series on
`R` with the signs `t`, its tests those with the opposite signs (`flipSigns t`), and a test `x`
meets a point `u` in the scalar `(u + x)_R`.

* **Polars and closure** (`polarOn`, `closureOn`, `polarOn_anti`, `subset_closureOn`,
  `polarOn_closureOn`, `closureOn_mono`): the polar of `U` among the series on `R` with the signs
  `t`, and the polar of the polar; Lemma 3.4(2) for predicates on the interface.
* **Tight types** (`IsTight`): a pair of points and tests, each the polar of the other
  (Definition 4.1). The tensor of tight types with the points `P` on `R` and `P'` on `R'` has the
  tests `pol(P + P')` and the points `cl(P + P')`; their par has the points `pol(X + X')` and the
  tests `cl(X + X')`, which include the sums `X + X'` of their tests. These are Theorem 4.10(1)
  with sums in place of the tensor of points (Paper III's Prog, where the tensor of points on
  disjoint interfaces is their sum, Theorem 2.8, LOG-008).
* **Executing one side of a point of a par** (`execute_mem_polarOn_of_add`): if `u` is in the
  polar of `U + U'` on the disjoint interfaces `P ∪ Q` and `y` is in `U'`, executing `Q` in `u + y`
  gives a member of the polar of `U` on `P`, by staging. This is the map that a point of a par
  gives (Paper III, Theorem 4.10(2)).

Package declarations used: `OneSetExecution`, `LiesOn`, `NoLiteralOn`, `flipSigns`,
`flipSigns_flipSigns`, `LiesOn.add`, `LiesOn.mono`, `LiesOn.mem`, `LiesOn.noLiteralOn`,
`execute_add_execute` (from `Execution.lean`).
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open OneSetExecution
open scoped Pointwise

universe u v

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

section Definitions

variable (q : Ser → Prop)

/-- The polar of `U` on the interface `R`, among the series on `R` with the signs `t`: those `x`
such that the focus `q` accepts `(u + x)_R` for every `u` in `U` (Paper III at main c907da17,
Section 3.2, before Lemma 3.4 (LOG-017)). With `t` the signs of the tests, it is the polar of a
predicate on points; with `t` those of the points, the polar of a predicate on tests. -/
def polarOn (t : Sym → Sign) (R : Set Sym) (U : Set Ser) : Set Ser :=
  {x | LiesOn x t R ∧ ∀ u ∈ U, q (execute R (u + x))}

/-- The closure of `U` on the interface `R` with the signs `t`: the polar of its polar. -/
def closureOn (t : Sym → Sign) (R : Set Sym) (U : Set Ser) : Set Ser :=
  polarOn q t R (polarOn q (flipSigns t) R U)

/-- **A tight type** on the interface `R` with the signs `t` (Paper III at main c907da17,
Definition 4.1 (LOG-028)): points `P` and tests `X`, each the polar of the other. -/
def IsTight (t : Sym → Sign) (R : Set Sym) (P X : Set Ser) : Prop :=
  X = polarOn q (flipSigns t) R P ∧ P = polarOn q t R X

end Definitions

variable {q : Ser → Prop}

theorem mem_polarOn {t : Sym → Sign} {R : Set Sym} {U : Set Ser} {x : Ser} :
    x ∈ polarOn q t R U ↔ LiesOn x t R ∧ ∀ u ∈ U, q (execute R (u + x)) :=
  Iff.rfl

/-- **Polars reverse the order** (Paper III at main c907da17, Lemma 3.4 (LOG-017), item (2)). -/
theorem polarOn_anti {t : Sym → Sign} {R : Set Sym} {U U' : Set Ser} (h : U ⊆ U') :
    polarOn q t R U' ⊆ polarOn q t R U :=
  fun _ hx => ⟨hx.1, fun u hu => hx.2 u (h hu)⟩

/-- **`U ≤ cl(U)`** (Paper III at main c907da17, Lemma 3.4 (LOG-017), item (2)), for `U` on the
interface. -/
theorem subset_closureOn {t : Sym → Sign} {R : Set Sym} {U : Set Ser}
    (hU : ∀ u ∈ U, LiesOn u t R) : U ⊆ closureOn q t R U :=
  fun u hu => ⟨hU u hu, fun x hx => by rw [add_comm]; exact hx.2 u hu⟩

/-- **`pol(cl(U)) = pol(U)`** (Paper III at main c907da17, Lemma 3.4 (LOG-017), item (2)), for `U`
on the interface. -/
theorem polarOn_closureOn {t : Sym → Sign} {R : Set Sym} {U : Set Ser}
    (hU : ∀ u ∈ U, LiesOn u t R) :
    polarOn q (flipSigns t) R (closureOn q t R U) = polarOn q (flipSigns t) R U := by
  refine Set.Subset.antisymm (polarOn_anti (subset_closureOn hU)) fun x hx => ⟨hx.1, ?_⟩
  intro c hc
  rw [add_comm]
  exact hc.2 x hx

theorem closureOn_mono {t : Sym → Sign} {R : Set Sym} {U U' : Set Ser} (h : U ⊆ U') :
    closureOn q t R U ⊆ closureOn q t R U' :=
  polarOn_anti (polarOn_anti h)

theorem liesOn_of_mem_polarOn {t : Sym → Sign} {R : Set Sym} {U : Set Ser} {x : Ser}
    (hx : x ∈ polarOn q t R U) : LiesOn x t R :=
  hx.1

theorem IsTight.liesOn_points {t : Sym → Sign} {R : Set Sym} {P X : Set Ser}
    (h : IsTight q t R P X) : ∀ u ∈ P, LiesOn u t R := by
  intro u hu
  rw [h.2] at hu
  exact hu.1

theorem IsTight.liesOn_tests {t : Sym → Sign} {R : Set Sym} {P X : Set Ser}
    (h : IsTight q t R P X) : ∀ x ∈ X, LiesOn x (flipSigns t) R := by
  intro x hx
  rw [h.1] at hx
  exact hx.1

/-- A test of a tight type meets each of its points in an outcome that the focus accepts. -/
theorem IsTight.meet {t : Sym → Sign} {R : Set Sym} {P X : Set Ser} (h : IsTight q t R P X)
    {u x : Ser} (hu : u ∈ P) (hx : x ∈ X) : q (execute R (u + x)) := by
  rw [h.1] at hx
  exact hx.2 u hu

/-- The sums of members of `U` on `P` and of `U'` on `Q` lie on `P ∪ Q`. -/
theorem liesOn_of_mem_add {t : Sym → Sign} {P Q : Set Sym} {U U' : Set Ser}
    (hU : ∀ x ∈ U, LiesOn x t P) (hU' : ∀ y ∈ U', LiesOn y t Q) :
    ∀ z ∈ U + U', LiesOn z t (P ∪ Q) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ((hU x hx).mono Set.subset_union_left).add ((hU' y hy).mono Set.subset_union_right)

/-- **Executing one side of a point of a par**: if `u` is in the polar of `U + U'` on the
disjoint interfaces `P ∪ Q`, and `y` is in `U'`, then executing `Q` in `u + y` gives a member of
the polar of `U` on `P`, by staging. -/
theorem execute_mem_polarOn_of_add {t : Sym → Sign} {P Q : Set Sym} (hPQ : Disjoint P Q)
    {U U' : Set Ser} (hU : ∀ x ∈ U, LiesOn x (flipSigns t) P)
    (hU' : ∀ y ∈ U', LiesOn y (flipSigns t) Q)
    {u : Ser} (hu : u ∈ polarOn q t (P ∪ Q) (U + U')) {y : Ser} (hy : y ∈ U') :
    execute Q (u + y) ∈ polarOn q t P U := by
  refine ⟨?_, fun x hx => ?_⟩
  · intro a s ha
    obtain ⟨haQ, ha⟩ := hasLiteral_execute ha
    rcases hasLiteral_add ha with ha | ha
    · obtain ⟨haPQ, hs⟩ := hu.1 a s ha
      exact ⟨haPQ.resolve_right haQ, hs⟩
    · exact absurd ((hU' y hy).mem ha) haQ
  · have hxQ : NoLiteralOn x Q := (hU x hx).noLiteralOn hPQ
    rw [add_comm, execute_add_execute Q P (u + y) x hxQ, Set.union_comm Q P,
      show u + y + x = x + y + u by rw [add_comm u y, add_comm (y + u) x, add_assoc]]
    exact hu.2 _ ⟨x, hx, y, hy, rfl⟩

end Contraction.UniformPoints
