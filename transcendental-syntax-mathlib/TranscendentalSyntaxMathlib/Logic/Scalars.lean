import TranscendentalSyntaxMathlib.Logic.Polars
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.TFAE

/-!
# Absorbed and fatal scalars

Paper III (Logic) at 964c2c6a, Section 3.4: Definition 3.7 (absorbed scalars, LOG-020),
Definition 3.8 (fatal scalars and (U0), LOG-021), Proposition 3.9 (fatal scalars, LOG-022) and
Proposition 3.10 (absorbed scalars on `I`, LOG-023), with the paragraph after Definition 3.7
(absorbed scalars keep every closed predicate).

## In a monoid

Proposition 3.9(1)–(4) is stated in Paper III for a commutative monoid `(M, +, 0)` with a
predicate `q` on `M` (`MonoidFocus M`):
* `MonoidFocus.absorbed`, `MonoidFocus.IsAbsorbing`, `MonoidFocus.fatal`,
  `MonoidFocus.SatisfiesU0`: Definitions 3.7 and 3.8;
* (1) `MonoidFocus.absorbedSubmonoid`, `MonoidFocus.add_mem_fatal`: only associativity is used;
* (2) `MonoidFocus.satisfiesU0_of_mem_fatal`: commutativity is used here, and only here;
* (3) `MonoidFocus.zmod_two_counterexample`, `MonoidFocus.nat_even_counterexample`;
* (4) `MonoidFocus.tfae_of_absorbing`: in a commutative monoid as in the paper, and
  `MonoidFocus.tfae_of_absorbing_two_sided` for any `(M, +)` with an element `z` that absorbs on
  both sides, `z + s = z = s + z`: neither associativity nor commutativity is used.

## On the scalars of a category

Here `C` is a category, `I` an object, and `q : Focus I I` a focus on the scalars `I ⟶ I`. In
`Prog` the scalars add, and `x ∘ u = u + x` on `I`; here the sum `s + c` of scalars is the
composite `s ≫ c`, so that the outcome of a point `s` of `I` against a test `c` of `I` is `s + c`.
* `Focus.accepted`, `Focus.absorbed`, `Focus.IsAbsorbing`, `Focus.fatal`, `Focus.SatisfiesU0`:
  Definitions 3.7 and 3.8 on the scalars.
* `Focus.tfae_of_absorbing`: the abstract form of Proposition 3.9(5), for a scalar `z` that absorbs
  on both sides (Paper III's `s_∞`): no commutativity is used.
* Proposition 3.10: (1) `Focus.polar_singleton_id`, `Focus.polar_accepted`,
  `Focus.testPolar_absorbed`, `Focus.closure_singleton_id` and their forms for commuting
  scalars; (2) `Focus.mapsTo_accepted_accepted_iff`, `Focus.mapsTo_absorbed_absorbed_iff`,
  `Focus.mapsTo_absorbed_accepted_iff`, `Focus.mapsTo_accepted_absorbed_iff`; (3)
  `Focus.id_mem_polar_sums_iff`, `Focus.absorbed_eq_accepted_iff`; (4)
  `Focus.absorbed_of_closed_under_sums`, `Focus.polar_sums_eq_empty`.
* The paragraph after Definition 3.7: `Focus.comp_mem_of_isTestClosed`,
  `Focus.comp_mem_of_isClosed`.
* For Theorem 4.2(1) and the abstract part of Proposition 3.14(1):
  `Focus.testPolar_univ_eq_empty`, `Focus.polar_univ_eq_empty`,
  `Focus.comp_mem_testPolar_univ`, `Focus.comp_mem_polar_univ`.

Commutativity of the scalars is a hypothesis `∀ s t : I ⟶ I, s ≫ t = t ≫ s` where it is used:
in Proposition 3.10(1), to identify a predicate on the points of `I` with one on its tests, and in
one case of 3.10(2). In a monoidal category with `I` its unit it always holds (the endomorphisms
of the unit object commute, by Kelly and Laplaza's argument).

It uses `Contraction.Logic.Focus` and its polars (`TranscendentalSyntaxMathlib.Logic.Polars`), and no declaration
of the core.
-/

namespace Contraction.Logic

open CategoryTheory Set

universe v u

/-! ## In a monoid -/

/-- A focus on a monoid `M` (Paper III at 964c2c6a, before Proposition 3.9): a predicate on `M`,
which accepts the elements that satisfy it. -/
abbrev MonoidFocus (M : Type*) := M → Prop

namespace MonoidFocus

variable {M : Type*} (q : MonoidFocus M)

section Add

variable [Add M]

/-- `Stab(q)`, Definition 3.7 (Paper III at 964c2c6a, LOG-020): the elements `c` absorbed by `q`,
those whose sum with an accepted element is accepted. -/
def absorbed : Set M := {c | ∀ s, q s → q (s + c)}

/-- Definition 3.8 (LOG-021): the elements `w` fatal for `q`, those with every `w + t` rejected. -/
def fatal : Set M := {w | ∀ t, ¬ q (w + t)}

/-- Condition (U0) of Definition 3.8 (LOG-021): no `t` has `q (t + s)` for every `s`. -/
def SatisfiesU0 : Prop := ¬ ∃ t, ∀ s, q (t + s)

end Add

/-- Definition 3.7: the focus is *absorbing* when it absorbs some element other than `0`. -/
def IsAbsorbing [AddZeroClass M] : Prop := ∃ c ∈ q.absorbed, c ≠ 0

/-- **Proposition 3.9(1)** (Paper III at 964c2c6a, LOG-022): the absorbed elements form a
submonoid. Only associativity is used. -/
def absorbedSubmonoid [AddMonoid M] : AddSubmonoid M where
  carrier := q.absorbed
  add_mem' {c d} hc hd s hs := by
    rw [← add_assoc]
    exact hd _ (hc s hs)
  zero_mem' s hs := by rwa [add_zero]

@[simp] theorem coe_absorbedSubmonoid [AddMonoid M] :
    (q.absorbedSubmonoid : Set M) = q.absorbed := rfl

/-- **Proposition 3.9(1)**: the fatal elements form an ideal, `w + c` being fatal when `w` is.
Only associativity is used. -/
theorem add_mem_fatal [AddSemigroup M] {w : M} (hw : w ∈ q.fatal) (c : M) :
    w + c ∈ q.fatal := fun t => by
  rw [add_assoc]
  exact hw _

/-- **Proposition 3.9(1)**: in a commutative monoid the ideal is two-sided. -/
theorem add_mem_fatal' [AddCommSemigroup M] {w : M} (hw : w ∈ q.fatal) (c : M) :
    c + w ∈ q.fatal := by
  rw [add_comm]
  exact q.add_mem_fatal hw c

/-- **Proposition 3.9(2)**: if some element is fatal, then (U0) holds. This is the only item of
Proposition 3.9 that uses commutativity. -/
theorem satisfiesU0_of_mem_fatal [AddCommMagma M] {w : M} (hw : w ∈ q.fatal) : q.SatisfiesU0 :=
  fun ⟨t, ht⟩ => hw t (add_comm t w ▸ ht w)

/-- **Proposition 3.9(3)**, first counterexample: in `ℤ/2` with the focus `= 0`, (U0) holds and
no element is fatal. -/
theorem zmod_two_counterexample :
    MonoidFocus.SatisfiesU0 (fun s : ZMod 2 => s = 0) ∧
      MonoidFocus.fatal (fun s : ZMod 2 => s = 0) = ∅ := by
  refine ⟨fun ⟨t, ht⟩ => ?_, eq_empty_iff_forall_notMem.2 fun w hw => hw w ?_⟩
  · have : ∀ t : ZMod 2, t + (t + 1) ≠ 0 := by decide
    exact this t (ht _)
  · have : ∀ w : ZMod 2, w + w = 0 := by decide
    exact this w

/-- **Proposition 3.9(3)**, second counterexample: in `(ℕ, +)`, in which `a + b = 0` only if
`a = b = 0`, with the focus "even", (U0) holds and no element is fatal. -/
theorem nat_even_counterexample :
    MonoidFocus.SatisfiesU0 (fun n : ℕ => Even n) ∧
      MonoidFocus.fatal (fun n : ℕ => Even n) = ∅ := by
  refine ⟨fun ⟨t, ht⟩ => ?_, eq_empty_iff_forall_notMem.2 fun w hw => hw w ⟨w, rfl⟩⟩
  have h0 := ht 0
  have h1 := ht 1
  rw [add_zero] at h0
  exact (Nat.even_add_one.1 h1) h0

/-- **Proposition 3.9(4)**, strengthened: for an element `z` that absorbs on both sides,
`z + s = z = s + z`, these are equivalent: `q` rejects `z`; `z` is fatal; some element is fatal;
(U0). Neither associativity nor commutativity is used. -/
theorem tfae_of_absorbing_two_sided [Add M] {z : M} (hz : ∀ s, z + s = z)
    (hz' : ∀ s, s + z = z) :
    List.TFAE [¬ q z, z ∈ q.fatal, ∃ w, w ∈ q.fatal, q.SatisfiesU0] := by
  tfae_have 1 → 2 := fun h t => by rwa [hz]
  tfae_have 2 → 3 := fun h => ⟨z, h⟩
  tfae_have 3 → 1 := fun ⟨w, hw⟩ => by simpa [hz'] using hw z
  tfae_have 1 → 4 := fun h ⟨t, ht⟩ => h (hz' t ▸ ht z)
  tfae_have 4 → 1 := fun h hq => h ⟨z, fun s => by rwa [hz]⟩
  tfae_finish

/-- **Proposition 3.9(4)** (Paper III at 964c2c6a, LOG-022): in a commutative monoid with an
absorbing element `z`, `z + s = z` for every `s`, these are equivalent: `q` rejects `z`; `z` is
fatal; some element is fatal; (U0). -/
theorem tfae_of_absorbing [AddCommMagma M] {z : M} (hz : ∀ s, z + s = z) :
    List.TFAE [¬ q z, z ∈ q.fatal, ∃ w, w ∈ q.fatal, q.SatisfiesU0] :=
  q.tfae_of_absorbing_two_sided hz fun s => add_comm s z ▸ hz s

end MonoidFocus

/-! ## On the scalars of a category -/

variable {C : Type u} [Category.{v} C]

namespace Focus

variable {I : C} (q : Focus I I)

/-- The accepted scalars: the focus `q` read as a predicate on the points, or on the tests,
of `I`. -/
def accepted {K : C} (q : Focus I K) : Set (I ⟶ K) := {s | q s}

/-- `Stab(q)`, Definition 3.7 (Paper III at 964c2c6a, LOG-020), on the scalars of a category,
which add by composition: the scalars `c` with `q (s ≫ c)` for every accepted `s`. -/
def absorbed : Set (I ⟶ I) := {c | ∀ s, q s → q (s ≫ c)}

/-- Definition 3.7: the focus is *absorbing* when it absorbs a scalar other than `𝟙 I`, the
`ζ` of `Prog`. -/
def IsAbsorbing : Prop := ∃ c ∈ q.absorbed, c ≠ 𝟙 I

/-- Definition 3.8 (LOG-021): the fatal scalars `w`, with every `w ≫ t` rejected: on `I`, no test
passes the point `w`. -/
def fatal : Set (I ⟶ I) := {w | ∀ t, ¬ q (w ≫ t)}

/-- Condition (U0) of Definition 3.8 (LOG-021): no scalar `t` has `q (t ≫ s)` for every `s`; on
`I`, no point passes every test. -/
def SatisfiesU0 : Prop := ¬ ∃ t : I ⟶ I, ∀ s : I ⟶ I, q (t ≫ s)

@[simp] theorem mem_accepted {K : C} (q : Focus I K) {s : I ⟶ K} : s ∈ q.accepted ↔ q s :=
  Iff.rfl

theorem id_mem_absorbed : 𝟙 I ∈ q.absorbed := fun s hs => by rwa [Category.comp_id]

/-- Proposition 3.9(1) on the scalars: sums of absorbed scalars are absorbed. -/
theorem comp_mem_absorbed {c d : I ⟶ I} (hc : c ∈ q.absorbed) (hd : d ∈ q.absorbed) :
    c ≫ d ∈ q.absorbed := fun s hs => by
  rw [← Category.assoc]
  exact hd _ (hc s hs)

/-- On `I`, a scalar is fatal exactly when no test passes the point `w`: `pol{w} = false`. -/
theorem mem_fatal_iff_polar {w : I ⟶ I} : w ∈ q.fatal ↔ q.polar {w} = ∅ := by
  simp [fatal, polar, eq_empty_iff_forall_notMem, Orthogonal]

/-- On `I`, (U0) says that no point passes every test: `pol(true) = false`. -/
theorem satisfiesU0_iff_testPolar_univ : q.SatisfiesU0 ↔ q.testPolar (univ : Set (I ⟶ I)) = ∅ := by
  simp [SatisfiesU0, testPolar, eq_empty_iff_forall_notMem, Orthogonal, lowerPolar]

/-- **Proposition 3.9(5)**, abstract form (Paper III at 964c2c6a, LOG-022): for a scalar `z` that
absorbs on both sides, `z ≫ s = z = s ≫ z` (Paper III's `s_∞`), these are equivalent: `q` rejects
`z`; `z` is fatal; some scalar is fatal; (U0); no point of `I` passes every test of `I`. No
commutativity of the scalars is used. -/
theorem tfae_of_absorbing {z : I ⟶ I} (hz : ∀ s, z ≫ s = z) (hz' : ∀ s, s ≫ z = z) :
    List.TFAE [¬ q z, z ∈ q.fatal, ∃ w, w ∈ q.fatal, q.SatisfiesU0,
      q.testPolar (univ : Set (I ⟶ I)) = ∅] := by
  tfae_have 1 → 2 := fun h t => by rwa [hz]
  tfae_have 2 → 3 := fun h => ⟨z, h⟩
  tfae_have 3 → 1 := fun ⟨w, hw⟩ => by simpa [hz'] using hw z
  tfae_have 1 → 4 := fun h ⟨t, ht⟩ => h (hz' t ▸ ht z)
  tfae_have 4 → 1 := fun h hq => h ⟨z, fun s => by rwa [hz]⟩
  tfae_have 4 ↔ 5 := q.satisfiesU0_iff_testPolar_univ
  tfae_finish

/-! ### Proposition 3.10: absorbed scalars on `I` -/

/-- **Proposition 3.10(1)** (Paper III at 964c2c6a, LOG-023): `pol{ζ} = q`, for the point
`𝟙 I` of `I`. -/
theorem polar_singleton_id : q.polar {𝟙 I} = q.accepted := by
  ext x
  simp [mem_polar]

/-- **Proposition 3.10(1)**: `pol(q) = Stab(q)`, with `q` on the points and `Stab(q)` on the
tests of `I`. No commutativity is used. -/
theorem polar_accepted : q.polar q.accepted = q.absorbed := rfl

/-- **Proposition 3.10(1)**: `pol(Stab(q)) = q`, with `Stab(q)` on the tests and `q` on the points
of `I`. No commutativity is used. -/
theorem testPolar_absorbed : q.testPolar q.absorbed = q.accepted := by
  ext t
  refine ⟨fun h => ?_, fun ht c hc => hc t ht⟩
  have := h (q.id_mem_absorbed)
  rwa [Orthogonal, Category.comp_id] at this

/-- **Proposition 3.10(1)**: `q` is closed on the points of `I`. -/
theorem isClosed_accepted : q.IsClosed q.accepted := by
  rw [← testPolar_absorbed]
  exact q.isClosed_testPolar _

/-- **Proposition 3.10(1)**: `Stab(q)` is closed on the tests of `I`. -/
theorem isTestClosed_absorbed : q.IsTestClosed q.absorbed := q.isTestClosed_polar _

/-- **Proposition 3.10(1)**: the closure of `ζ` on the tests of `I` is `Stab(q)`. -/
theorem testClosure_singleton_id : q.testClosure {𝟙 I} = q.absorbed := by
  ext c
  simp only [testClosure, mem_polar, mem_testPolar, mem_singleton_iff, forall_eq,
    Category.comp_id, absorbed, Set.mem_ofPred_eq]

section Commute

variable (hcomm : ∀ s t : I ⟶ I, s ≫ t = t ≫ s)
include hcomm

/-- **Proposition 3.10(1)**, as stated, for commuting scalars: `pol(q) = Stab(q)` on the points
of `I` as well. -/
theorem testPolar_accepted_of_comm : q.testPolar q.accepted = q.absorbed := by
  ext c
  refine ⟨fun h s hs => ?_, fun h s hs => ?_⟩
  · have := h hs
    rwa [Orthogonal, hcomm] at this
  · change q (c ≫ s)
    rw [hcomm]
    exact h s hs

/-- **Proposition 3.10(1)**, for commuting scalars: `pol(Stab(q)) = q` on the tests of `I`. -/
theorem polar_absorbed_of_comm : q.polar q.absorbed = q.accepted := by
  ext t
  refine ⟨fun h => ?_, fun ht c hc => ?_⟩
  · have := h (q.id_mem_absorbed)
    rwa [Orthogonal, Category.id_comp] at this
  · change q (c ≫ t)
    rw [hcomm]
    exact hc t ht

/-- **Proposition 3.10(1)**, for commuting scalars: `cl{ζ} = Stab(q)` on the points of `I`. -/
theorem closure_singleton_id : q.closure {𝟙 I} = q.absorbed := by
  rw [closure_eq_testPolar, polar_singleton_id, q.testPolar_accepted_of_comm hcomm]

/-- **Proposition 3.10(1)**, for commuting scalars: `Stab(q)` is closed on the points of `I`. -/
theorem isClosed_absorbed : q.IsClosed q.absorbed := by
  rw [← q.testPolar_accepted_of_comm hcomm]
  exact q.isClosed_testPolar _

/-- **Proposition 3.10(1)**, for commuting scalars: `q` is closed on the tests of `I`. -/
theorem isTestClosed_accepted : q.IsTestClosed q.accepted := by
  rw [← q.polar_absorbed_of_comm hcomm]
  exact q.isTestClosed_polar _

end Commute

/-- The predicate `q + q` on the scalars: the sums `a ≫ b` of two accepted scalars. -/
def sums : Set (I ⟶ I) := image2 (· ≫ ·) q.accepted q.accepted

theorem mem_polar_sums {c : I ⟶ I} :
    c ∈ q.polar q.sums ↔ ∀ a b, q a → q b → q (a ≫ b ≫ c) := by
  simp only [mem_polar, sums, forall_mem_image2, mem_accepted, Category.assoc]
  exact ⟨fun h a b ha hb => h a ha b hb, fun h x hx y hy => h x y hx hy⟩

/-- **Proposition 3.10(2)**, `K = K' = q`: the scalars `c` that send `q` into `q` are the absorbed
scalars. -/
theorem mapsTo_accepted_accepted_iff {c : I ⟶ I} :
    MapsTo (· ≫ c) q.accepted q.accepted ↔ c ∈ q.absorbed :=
  Iff.rfl

/-- **Proposition 3.10(2)**, `K = K' = Stab(q)`: the scalars that send `Stab(q)` into `Stab(q)` are
the absorbed scalars. -/
theorem mapsTo_absorbed_absorbed_iff {c : I ⟶ I} :
    MapsTo (· ≫ c) q.absorbed q.absorbed ↔ c ∈ q.absorbed := by
  refine ⟨fun h => ?_, fun hc k hk => q.comp_mem_absorbed hk hc⟩
  simpa using h q.id_mem_absorbed

/-- **Proposition 3.10(2)**, `K = Stab(q)` and `K' = q`: the scalars that send `Stab(q)` into `q`
are the accepted scalars. This case uses commutativity. -/
theorem mapsTo_absorbed_accepted_iff (hcomm : ∀ s t : I ⟶ I, s ≫ t = t ≫ s) {c : I ⟶ I} :
    MapsTo (· ≫ c) q.absorbed q.accepted ↔ q c := by
  refine ⟨fun h => ?_, fun hc k hk => ?_⟩
  · simpa using h q.id_mem_absorbed
  · change q (k ≫ c)
    rw [hcomm]
    exact hk c hc

/-- **Proposition 3.10(2)**, `K = q` and `K' = Stab(q)`: the scalars that send `q` into `Stab(q)`
are those that satisfy `pol(q + q)`. -/
theorem mapsTo_accepted_absorbed_iff {c : I ⟶ I} :
    MapsTo (· ≫ c) q.accepted q.absorbed ↔ c ∈ q.polar q.sums := by
  rw [mem_polar_sums]
  exact ⟨fun h a b ha hb => h hb a ha, fun h a ha s hs => h s a hs ha⟩

/-- `q` is closed under sums. -/
def ClosedUnderSums : Prop := ∀ a b, q a → q b → q (a ≫ b)

/-- **Proposition 3.10(3)**: `ζ` satisfies `pol(q + q)` exactly when `q` is closed under
sums. -/
theorem id_mem_polar_sums_iff : 𝟙 I ∈ q.polar q.sums ↔ q.ClosedUnderSums := by
  simp [mem_polar_sums, ClosedUnderSums]

/-- **Proposition 3.10(3)**: `Stab(q) = q` exactly when `q` accepts `ζ` and is closed under
sums. -/
theorem absorbed_eq_accepted_iff :
    q.absorbed = q.accepted ↔ q (𝟙 I) ∧ q.ClosedUnderSums := by
  refine ⟨fun h => ⟨?_, fun a b ha hb => ?_⟩, fun ⟨h1, hs⟩ => ?_⟩
  · change 𝟙 I ∈ q.accepted
    rw [← h]
    exact q.id_mem_absorbed
  · have hb' : b ∈ q.absorbed := by rw [h]; exact hb
    exact hb' a ha
  · ext c
    refine ⟨fun hc => ?_, fun hc s hs' => hs s c hs' hc⟩
    change q c
    simpa using hc _ h1

/-- **Proposition 3.10(4)**: a focus closed under sums absorbs every scalar that it accepts. -/
theorem absorbed_of_closed_under_sums (hs : q.ClosedUnderSums) {c : I ⟶ I} (hc : q c) :
    c ∈ q.absorbed := fun s hs' => hs s c hs' hc

/-- **Proposition 3.10(4)**: if the scalars are zero-sum-free and `q` absorbs no scalar other than
`ζ` but accepts one, then no scalar satisfies `pol(q + q)`. Zero-sum-freeness is a hypothesis:
in `Prog` it is Lemma 2.13(1). -/
theorem polar_sums_eq_empty (hzsf : ∀ a b : I ⟶ I, a ≫ b = 𝟙 I → a = 𝟙 I)
    (habs : q.absorbed = {𝟙 I}) {a : I ⟶ I} (ha : q a) (ha1 : a ≠ 𝟙 I) :
    q.polar q.sums = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun c hc => ha1 (hzsf a c ?_)
  have : a ≫ c ∈ q.absorbed := (q.mapsTo_accepted_absorbed_iff.2 hc) ha
  rwa [habs] at this

/-- The paragraph after Definition 3.7: absorbed scalars keep every closed predicate on the tests:
if `X` is closed, `x` satisfies `X` and `c` is absorbed, then `x ≫ c` satisfies `X`. -/
theorem comp_mem_of_isTestClosed {R : C} {X : Set (R ⟶ I)} (hX : q.IsTestClosed X) {x : R ⟶ I}
    (hx : x ∈ X) {c : I ⟶ I} (hc : c ∈ q.absorbed) : x ≫ c ∈ X := by
  rw [← hX]
  intro u hu
  have := hc _ (hu hx)
  rwa [Orthogonal, ← Category.assoc]

/-- The paragraph after Definition 3.7: for commuting scalars, absorbed scalars keep every closed
predicate on the points: if `U` is closed, `U(u)` and `c` is absorbed, then `U(u + c)`, the
point `u + c` being `c ≫ u`. -/
theorem comp_mem_of_isClosed (hcomm : ∀ s t : I ⟶ I, s ≫ t = t ≫ s) {R : C}
    {U : Set (I ⟶ R)} (hU : q.IsClosed U) {u : I ⟶ R} (hu : u ∈ U) {c : I ⟶ I}
    (hc : c ∈ q.absorbed) : c ≫ u ∈ U := by
  rw [← hU]
  intro x hx
  have := hc _ (hx hu)
  rwa [Orthogonal, Category.assoc, hcomm]

/-! ### `s_∞` and the closed predicate `false` (for Theorem 4.2 and Proposition 3.14(1)) -/

/-- If `R` has a test and `q` satisfies (U0), no point of `R` passes every test of `R`: `false` is
closed on the points of `R`. In `Prog` every interface has the test `ζ`. -/
theorem testPolar_univ_eq_empty (hU0 : q.SatisfiesU0) {R : C} (x₀ : R ⟶ I) :
    q.testPolar (univ : Set (R ⟶ I)) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun u hu => hU0 ⟨u ≫ x₀, fun s => ?_⟩
  have := hu (mem_univ (x₀ ≫ s))
  rwa [Orthogonal, ← Category.assoc] at this

/-- If `R` has a point and no test of `I` passes every point of `I`, no test of `R` passes every
point of `R`: `false` is closed on the tests of `R`. -/
theorem polar_univ_eq_empty (hU0 : q.polar (univ : Set (I ⟶ I)) = ∅) {R : C} (u₀ : I ⟶ R) :
    q.polar (univ : Set (I ⟶ R)) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have : u₀ ≫ x ∈ q.polar (univ : Set (I ⟶ I)) := fun s _ => by
    have := hx (mem_univ (s ≫ u₀))
    rwa [Orthogonal, Category.assoc] at this
  rw [hU0] at this
  exact this

/-- If `q` accepts a scalar `z` with `z ≫ s = z` for every `s` (Paper III's `s_∞`) and `R` has a
point `u₀`, then the point `z ≫ u₀` passes every test of `R`. -/
theorem comp_mem_testPolar_univ {z : I ⟶ I} (hz : ∀ s, z ≫ s = z) (hq : q z) {R : C}
    (u₀ : I ⟶ R) : z ≫ u₀ ∈ q.testPolar (univ : Set (R ⟶ I)) := fun x _ => by
  rwa [Orthogonal, Category.assoc, hz]

/-- If `q` accepts a scalar `z` with `s ≫ z = z` for every `s` and `R` has a test `x₀`, then the
test `x₀ ≫ z` passes every point of `R`. -/
theorem comp_mem_polar_univ {z : I ⟶ I} (hz : ∀ s, s ≫ z = z) (hq : q z) {R : C}
    (x₀ : R ⟶ I) : x₀ ≫ z ∈ q.polar (univ : Set (I ⟶ R)) := fun u _ => by
  rwa [Orthogonal, ← Category.assoc, hz]

end Focus

end Contraction.Logic
