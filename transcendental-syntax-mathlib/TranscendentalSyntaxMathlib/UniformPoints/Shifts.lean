import Mathlib.Tactic.Abel
import TranscendentalSyntaxMathlib.UniformPoints.Polars

/-!
# Shift systems, shiftable tests and safe points

The words of the proof of Paper III (Logic) at main c907da17, Lemma 5.83 (LOG-196, shapes), in its
appendix proof, which Theorem 5.84 (LOG-194, every formula) uses, stated for any focus `q` over any
model of the rules of `Execution.lean`. In Paper III a shift set `Θ` tolerates the scalars `L_Θ`,
those `l` with `q(l + j E_0)` for every `j ∈ Θ`, and `K_Θ` is the set of the scalars `c` with
`q(c + l)` for every tolerated `l`; a test is *shiftable* when it stays a test as a tolerated
scalar is added. Here the tolerated scalars are any nonempty set `L` of scalars, and the
condition on them is the one that the proofs use.

* **Shift systems** (`acceptedWith`, `ShiftSystem`, `ShiftSystem.Unital`): a nonempty set `L` of
  scalars, the tolerated scalars, and a scalar `κ`, the gain, such that `K_L + K_L + κ ⊆ K_L`,
  where `K_L` (`acceptedWith q L`) is the set of the scalars `c` with `q(c + l)` for every `l ∈ L`.
  It is unital when `κ = 0`. In Paper III, `K_Θ + K_Θ ⊆ K_Θ` holds when the focus stacks on `Θ`,
  `L_Θ + L_Θ ⊆ L_Θ`; the stacking condition itself is not needed.
* **Shiftable tests and safe points** (`Shiftable`, `Safe`): a series `x` on the interface, with
  the signs of its tests, is shiftable for a type when `x + l` is a test for every tolerated `l`;
  a series `v` on the interface, with the signs of its points, is safe when every shiftable test
  meets it in `K_L`.
* **Shiftable tests meet points in `K_L`** (`shiftable_iff_of_eq_polarOn`, `shiftable_iff`): for
  a type whose tests are the polar of a predicate `U` on points, `x` is shiftable exactly when it
  meets every member of `U` in `K_L`; so, for a tight type, exactly when it meets every point in
  `K_L`. Hence every point of a tight type is safe (`safe_of_mem_points`).
* **The unit** (`acceptedWith_singleton_zero`, `shiftable_singleton_zero_iff`): with `L = {0}`,
  `K_L` is the set of the accepted scalars and the shiftable tests are the tests.
* **Shiftable tests combine** (`Shiftable.par`, `Shiftable.tensor`), Lemma U1 of the targets of
  Theorem 5.84, Step 0 of the appendix proof of Lemma 5.83: for shiftable tests `x` and `y` of tight
  types `A` and `B`, `x + y + t` is a shiftable test of their par for every tolerated `t`, as
  `(x + t) + (y + l)` is a sum of tests; and `x + y + κ` is a shiftable test of their tensor, as it
  meets a sum `u + v` of points in `(u + x)_R + (v + y)_{R'} + κ ∈ K_L + K_L + κ ⊆ K_L`, by
  independent parts. Only `K_L + K_L + κ ⊆ K_L` is used.

Package declarations used: `OneSetExecution`, `IsScalar`, `IsScalar.liesOn`,
`IsScalar.noLiteralOn`, `LiesOn`, `LiesOn.add`, `LiesOn.mono`, `LiesOn.noLiteralOn`,
`NoLiteralOn.add`, `flipSigns`, `execute_add_of_noLiteralOn'`, `isScalar_execute_add` (from
`Execution.lean`); `polarOn`, `closureOn`, `IsTight`, `IsTight.liesOn_points`,
`IsTight.liesOn_tests`, `subset_closureOn`, `liesOn_of_mem_add` (from `Polars.lean`).
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open OneSetExecution
open scoped Pointwise

universe u v

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

section Definitions

variable (q : Ser → Prop)

/-- **`K_L`**: the scalars `c` that the focus accepts with every scalar of `L` added,
`q(c + l)` for every `l ∈ L` (Paper III at main c907da17, the appendix proof of Lemma 5.83
(LOG-196), where `L` is the set `L_Θ` of the scalars that a shift set tolerates). -/
def acceptedWith (L : Set Ser) : Set Ser :=
  {c | IsScalar c ∧ ∀ l ∈ L, q (c + l)}

/-- **A shift system** for the focus `q`: a nonempty set of scalars, the tolerated scalars `L`, and
a scalar, the gain `κ`, with `K_L + K_L + κ ⊆ K_L`. -/
structure ShiftSystem where
  /-- The tolerated scalars `L`. -/
  tolerated : Set Ser
  /-- The gain `κ`. -/
  gain : Ser
  nonempty : tolerated.Nonempty
  isScalar_tolerated : ∀ l ∈ tolerated, IsScalar l
  isScalar_gain : IsScalar gain
  /-- `K_L + K_L + κ ⊆ K_L`. -/
  add_add_mem : ∀ c ∈ acceptedWith q tolerated, ∀ c' ∈ acceptedWith q tolerated,
    c + c' + gain ∈ acceptedWith q tolerated

/-- A shift system is **unital** when its gain is the unit `0`. -/
def ShiftSystem.Unital (S : ShiftSystem q) : Prop :=
  S.gain = 0

variable {q} (S : ShiftSystem q)

/-- **A shiftable test** for the type with the tests `X` on the interface `R` with the signs `t`:
a series `x` on `R`, with the signs of the tests, such that `x + l` is a test for every tolerated
scalar `l`. -/
def Shiftable (t : Sym → Sign) (R : Set Sym) (X : Set Ser) (x : Ser) : Prop :=
  LiesOn x (flipSigns t) R ∧ ∀ l ∈ S.tolerated, x + l ∈ X

/-- **A safe point** for the type with the tests `X` on the interface `R` with the signs `t`: a
series `v` on `R`, with the signs of the points, that every shiftable test meets in `K_L`. -/
def Safe (t : Sym → Sign) (R : Set Sym) (X : Set Ser) (v : Ser) : Prop :=
  LiesOn v t R ∧ ∀ x, Shiftable S t R X x → execute R (v + x) ∈ acceptedWith q S.tolerated

end Definitions

variable {q : Ser → Prop} (S : ShiftSystem q)

/-- **A shiftable test meets the generators in `K_L`**: for a type whose tests are the polar of a
predicate `U` on its points, a series `x` on the interface is shiftable exactly when it meets
every member of `U` in `K_L` (Paper III at main c907da17, the appendix proof of Lemma 5.83
(LOG-196): "if the type is generated by a set of points, it suffices to check this against
them"). -/
theorem shiftable_iff_of_eq_polarOn {t : Sym → Sign} {R : Set Sym} {U X : Set Ser}
    (hX : X = polarOn q (flipSigns t) R U) (hU : ∀ u ∈ U, LiesOn u t R) {x : Ser} :
    Shiftable S t R X x ↔
      LiesOn x (flipSigns t) R ∧ ∀ u ∈ U, execute R (u + x) ∈ acceptedWith q S.tolerated := by
  subst hX
  constructor
  · rintro ⟨hx, hxl⟩
    refine ⟨hx, fun u hu => ⟨isScalar_execute_add (hU u hu) hx, fun l hl => ?_⟩⟩
    have h := (hxl l hl).2 u hu
    rwa [← add_assoc, execute_add_of_noLiteralOn' R _ ((S.isScalar_tolerated l hl).noLiteralOn R)]
      at h
  · rintro ⟨hx, hxu⟩
    refine ⟨hx, fun l hl => ⟨hx.add ((S.isScalar_tolerated l hl).liesOn _ R), fun u hu => ?_⟩⟩
    rw [← add_assoc, execute_add_of_noLiteralOn' R _ ((S.isScalar_tolerated l hl).noLiteralOn R)]
    exact (hxu u hu).2 l hl

/-- **Shiftable exactly when meeting every point in `K_L`** (target statement for shift systems):
for a tight type, a series `x` on the interface, with the signs of the tests, is shiftable exactly
when it meets every point in `K_L`. -/
theorem shiftable_iff {t : Sym → Sign} {R : Set Sym} {P X : Set Ser} (h : IsTight q t R P X)
    {x : Ser} :
    Shiftable S t R X x ↔
      LiesOn x (flipSigns t) R ∧ ∀ u ∈ P, execute R (u + x) ∈ acceptedWith q S.tolerated :=
  shiftable_iff_of_eq_polarOn S h.1 h.liesOn_points

/-- A shiftable test of a tight type meets each of its points in `K_L`. -/
theorem Shiftable.meet {t : Sym → Sign} {R : Set Sym} {P X : Set Ser} (h : IsTight q t R P X)
    {x : Ser} (hx : Shiftable S t R X x) {u : Ser} (hu : u ∈ P) :
    execute R (u + x) ∈ acceptedWith q S.tolerated :=
  ((shiftable_iff S h).1 hx).2 u hu

/-- **Every point of a tight type is safe.** -/
theorem safe_of_mem_points {t : Sym → Sign} {R : Set Sym} {P X : Set Ser}
    (h : IsTight q t R P X) {v : Ser} (hv : v ∈ P) : Safe S t R X v :=
  ⟨h.liesOn_points v hv, fun _ hx => hx.meet S h hv⟩

/-- With the tolerated scalars `{0}`, `K_L` is the set of the scalars that the focus accepts. -/
theorem acceptedWith_singleton_zero :
    acceptedWith q ({0} : Set Ser) = {c | IsScalar c ∧ q c} := by
  ext c
  simp [acceptedWith]

/-- With the tolerated scalars `{0}`, the shiftable tests of a type are its tests on the
interface. -/
theorem shiftable_singleton_zero_iff (h0 : S.tolerated = {0}) {t : Sym → Sign} {R : Set Sym}
    {X : Set Ser} {x : Ser} : Shiftable S t R X x ↔ LiesOn x (flipSigns t) R ∧ x ∈ X := by
  simp [Shiftable, h0]

/-! ## Shiftable tests combine -/

/-- **Shiftable tests combine at a par** (Lemma U1 of the targets of Theorem 5.84 (LOG-194), the
par; Step 0 of the appendix proof of Lemma 5.83 (LOG-196) at a par): for shiftable tests `x` of
`A` and `y` of `B`, and a tolerated `l₀`, `x + y + l₀` is a shiftable test of the par of `A` and
`B`, whose tests are the closure of the sums of tests: for a tolerated `l`, it is
`(x + l₀) + (y + l)`, a sum of tests. -/
theorem Shiftable.par {t : Sym → Sign} {R R' : Set Sym} {P X P' X' : Set Ser}
    (hA : IsTight q t R P X) (hB : IsTight q t R' P' X') {x y : Ser}
    (hx : Shiftable S t R X x) (hy : Shiftable S t R' X' y) {l₀ : Ser} (hl₀ : l₀ ∈ S.tolerated) :
    Shiftable S t (R ∪ R') (closureOn q (flipSigns t) (R ∪ R') (X + X')) (x + y + l₀) := by
  refine ⟨((hx.1.mono Set.subset_union_left).add (hy.1.mono Set.subset_union_right)).add
    ((S.isScalar_tolerated l₀ hl₀).liesOn _ _), fun l hl => ?_⟩
  refine subset_closureOn (liesOn_of_mem_add hA.liesOn_tests hB.liesOn_tests) ?_
  rw [show x + y + l₀ + l = (x + l₀) + (y + l) by abel]
  exact Set.add_mem_add (hx.2 l₀ hl₀) (hy.2 l hl)

/-- **Shiftable tests combine at a tensor** (Lemma U1 of the targets of Theorem 5.84 (LOG-194),
the tensor; Step 0 of the appendix proof of Lemma 5.83 (LOG-196) at a tensor): for shiftable tests
`x` of `A` on `R` and `y` of `B` on `R'`, with `R` and `R'` disjoint, `x + y + κ` is a shiftable
test of the tensor of `A` and `B`, whose tests are the polar of the sums of points: by
independent parts it meets `u + v` in `(u + x)_R + (v + y)_{R'} + κ ∈ K_L + K_L + κ ⊆ K_L`. -/
theorem Shiftable.tensor {t : Sym → Sign} {R R' : Set Sym} (hRR' : Disjoint R R')
    {P X P' X' : Set Ser} (hA : IsTight q t R P X) (hB : IsTight q t R' P' X') {x y : Ser}
    (hx : Shiftable S t R X x) (hy : Shiftable S t R' X' y) :
    Shiftable S t (R ∪ R') (polarOn q (flipSigns t) (R ∪ R') (P + P')) (x + y + S.gain) := by
  refine (shiftable_iff_of_eq_polarOn S rfl
    (liesOn_of_mem_add hA.liesOn_points hB.liesOn_points)).2 ⟨?_, ?_⟩
  · exact ((hx.1.mono Set.subset_union_left).add (hy.1.mono Set.subset_union_right)).add
      (S.isScalar_gain.liesOn _ _)
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have hux : NoLiteralOn (u + x) R' :=
    ((hA.liesOn_points u hu).noLiteralOn hRR').add (hx.1.noLiteralOn hRR')
  have hvy : NoLiteralOn (v + y) R :=
    ((hB.liesOn_points v hv).noLiteralOn hRR'.symm).add (hy.1.noLiteralOn hRR'.symm)
  rw [show u + v + (x + y + S.gain) = (u + x) + (v + y) + S.gain by abel,
    execute_add_of_noLiteralOn' _ _ (S.isScalar_gain.noLiteralOn _),
    execute_union R R' _ _ hRR' hux hvy]
  exact S.add_add_mem _ (hx.meet S hA hu) _ (hy.meet S hB hv)

end Contraction.UniformPoints
