import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TranscendentalSyntaxMathlib.Connections.NoBestClosing

/-!
# The five foci

Paper III (Logic) at main bf83d994: the five foci of Definition 3.2 (LOG-015), the foci `F_+` and
`F_pow` and the predicates `G` and `M` before Proposition 3.12, bounded foci (Definition 3.11,
LOG-024), Proposition 3.12 (three classes of foci, LOG-025) with its table of the scalars that
each of the seven foci absorbs and of their classes, and, for `Prog`, Proposition 3.14(1) and (3)
(LOG-027), Example 4.4 (LOG-031), last claim, and Theorem 4.7(3)(a) (LOG-034) at these foci.

**The scalars.** The paper's scalars are the series without literals at `1`: functions from the
configurations without literals to `[0, ∞]`, added pointwise. Here `W` is any type, read as the
configurations without literals, with a point `e`, read as the empty configuration `[ ]`; the
scalars are `W → ℝ≥0∞`, and `Pi.single e c` is the scalar `c · [ ]`. The augmentation is the sum of
the weights (`Weights.aug`). For `F_+`, and for `F_set` to reject `s_∞`, a second point `nil ≠ e`
is needed, read as the configuration `[nil]`.

**The foci** are monoid foci on `W → ℝ≥0∞` (`MonoidFocus`): `Weights.finFocus` (`aug(s) < ∞`),
`Weights.oneFocus` (`aug(s) = 1`), `Weights.eFocus` (`s = [ ]`), `Weights.goiFocus`
(`0 < s([ ]) < ∞`), `Weights.setFocus` (`s = λ [ ]` with `λ ∈ (0, ∞]`), `Weights.plusFocus` and
`Weights.powFocus`; `Weights.finiteAtE` and `Weights.multiples` are Paper III's `G` and `M`, and
`Weights.IsBounded` is Definition 3.11.

**Two numbers.** None of this needs the literals or the execution of the series: the five foci,
`F_pow`, `G` and `M` read only two numbers of a scalar `s`, the weight `s([ ])` and the total weight
of the other configurations (`Weights.readings`, an additive map to `[0, ∞]²`,
`Weights.readingsHom`; `Weights.foci_iff_readings`). `F_+` reads more: with a third configuration it
tells `[nil]` from another scalar with the same two readings (`Weights.plusFocus_reads_more`).

**Proposition 3.12.**
* (1) `s_∞` (`⊤`) absorbs every scalar (`Weights.top_add`), so a focus that is not absorbing
  rejects it and satisfies (U0) (`Weights.rejects_top_of_not_isAbsorbing`).
* (2) A focus that accepts some scalar is not both bounded and absorbing
  (`Weights.not_isBounded_of_isAbsorbing`); the empty focus is both
  (`Weights.isBounded_false`, `Weights.isAbsorbing_false`).
* (3) The scalars that each focus absorbs (`Weights.absorbed_eFocus`, `Weights.absorbed_oneFocus`,
  `Weights.absorbed_finFocus`, `Weights.absorbed_goiFocus`, `Weights.absorbed_setFocus`,
  `Weights.absorbed_plusFocus`, `Weights.absorbed_powFocus`) and the classes
  (`Weights.classes`): `F_e` and `F_1` are bounded, `F_fin`, `F_GoI` and `F_set` absorbing, and
  `F_+` and `F_pow` neither.
* The seven foci reject `s_∞` (`Weights.rejects_top`), and `F_e`, `F_1`, `F_+` and `F_pow`
  reject `ζ` (`Weights.rejects_zero`).

**For `Prog`.** Over a model of the rules of execution with an additive equivalence `φ` from the
series over no symbols to a commutative monoid `M`, a monoid focus `P` on `M` gives the focus
`Prog.focusOf (P ∘ φ)` on the scalars of `Prog`; its absorbed scalars are those that `φ` sends to
elements that `P` absorbs, and it is absorbing exactly when `P` is
(`Prog.mem_absorbed_focusOf_iff`, `Prog.isAbsorbing_focusOf_iff`,
`Prog.absorbed_focusOf_eq_id_iff`). For the paper's series, `M = W → ℝ≥0∞`; then `Prog` has the
scalar `s_∞` (`Prog.exists_infinity`) and zero-sum-free scalars (`Prog.eq_id_of_comp_eq_id`), and:
* at the seven foci, `false` is closed on the points and on the tests of every interface
  (Proposition 3.14(1)), and `(I, false, false)` is an interval type and not a tight one
  (Example 4.4) (`Prog.sevenFoci`, from `Prog.isClosed_empty_focusOf` and
  `Prog.isInterval_not_isTight_focusOf`);
* at `F_e`, `F_1`, `F_+` and `F_pow`, `{ζ} ∪ q` has the closure `true` and is not closed
  (Proposition 3.14(3)), and the inclusion of the interval types into the compatible types has
  neither a left nor a right adjoint (Theorem 4.7(3)(a)) (`Prog.fourFoci`, from
  `Prog.not_isClosed_union_focusOf` and `Prog.no_adjoint_focusOf`).

It uses `MonoidFocus`, `MonoidFocus.absorbed`, `MonoidFocus.IsAbsorbing` and
`MonoidFocus.absorbedSubmonoid` (`Types/`), `Prog.focusOf`, `Prog.scalar_comp_series`,
`Prog.id_unit_series` and `Prog.isClosed_empty_of_not` (`Connections/ProgTypes.lean`),
`MonoidFocus.not_and_satisfiesU0_of_not_isAbsorbing` and `Prog.not_isClosed_union`
(`Connections/Observation.lean`), and `Prog.no_adjoint_of_not_isAbsorbing` and
`Prog.isInterval_not_isTight_ofTests_empty` (`Connections/NoBestClosing.lean`).
-/

open scoped ENNReal

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Set

universe u v w

namespace Weights

variable {W : Type w}

/-! ### Scalars as weights -/

/-- The *augmentation* `aug(s)` of a scalar: the sum of its weights (Paper III (Logic) at main
bf83d994, Definition 3.2, LOG-015). -/
noncomputable def aug (s : W → ℝ≥0∞) : ℝ≥0∞ := ∑' E, s E

theorem aug_add (s t : W → ℝ≥0∞) : aug (s + t) = aug s + aug t := tsum_add

theorem aug_eq_zero_iff {s : W → ℝ≥0∞} : aug s = 0 ↔ s = 0 := by
  rw [aug, tsum_eq_zero_iff, funext_iff]
  rfl

theorem le_aug (s : W → ℝ≥0∞) (E : W) : s E ≤ aug s := le_tsum s E

/-- If adding `c` to a scalar with finite weights leaves it unchanged, `c = 0`. -/
theorem eq_zero_of_add_eq_self {s c : W → ℝ≥0∞} (hs : ∀ E, s E ≠ ∞) (h : s + c = s) : c = 0 :=
  funext fun E => (ENNReal.add_right_inj (hs E)).1 ((congrFun h E).trans (add_zero (s E)).symm)

/-! ### The foci that need no point -/

/-- `F_fin` (Paper III (Logic) at main bf83d994, Definition 3.2, LOG-015): finite
augmentation. -/
def finFocus : MonoidFocus (W → ℝ≥0∞) := fun s => aug s < ∞

/-- `F_1` (Definition 3.2): augmentation `1`. -/
def oneFocus : MonoidFocus (W → ℝ≥0∞) := fun s => aug s = 1

/-- A focus is *bounded* (Definition 3.11, LOG-024) when, at every configuration `E` without
literals, the weights `t(E)` of the accepted scalars have a finite bound; `sup ∅ = 0`. -/
def IsBounded (q : MonoidFocus (W → ℝ≥0∞)) : Prop := ∀ E, ⨆ (t) (_ : q t), t E < ∞

/-! ### `s_∞` -/

/-- **Lemma 2.13(2)** (LOG-013): `s_∞`, the weight `∞` everywhere, absorbs every scalar. -/
theorem top_add (s : W → ℝ≥0∞) : ⊤ + s = ⊤ :=
  funext fun E => _root_.top_add (s E)

theorem top_ne_zero [Nonempty W] : (⊤ : W → ℝ≥0∞) ≠ 0 := fun h =>
  ENNReal.top_ne_zero (congrFun h (Classical.arbitrary W))

/-- **Proposition 3.12(1)** (Paper III (Logic) at main bf83d994, LOG-025): a focus that is not
absorbing rejects `s_∞` and satisfies (U0). -/
theorem rejects_top_of_not_isAbsorbing [Nonempty W] {q : MonoidFocus (W → ℝ≥0∞)}
    (h : ¬ q.IsAbsorbing) : ¬ q ⊤ ∧ q.SatisfiesU0 :=
  q.not_and_satisfiesU0_of_not_isAbsorbing top_add top_ne_zero h

/-! ### Proposition 3.12(2) -/

/-- **Proposition 3.12(2)** (Paper III (Logic) at main bf83d994, LOG-025): no focus that accepts
some scalar is both bounded and absorbing. -/
theorem not_isBounded_of_isAbsorbing {q : MonoidFocus (W → ℝ≥0∞)} {s : W → ℝ≥0∞} (hs : q s)
    (ha : q.IsAbsorbing) : ¬ IsBounded q := by
  obtain ⟨c, hc, hc0⟩ := ha
  obtain ⟨E, hE⟩ : ∃ E, c E ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact hc0 (funext h)
  intro hb
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hE (hb E).ne
  have hmem : n • c ∈ q.absorbedSubmonoid := AddSubmonoid.nsmul_mem _ hc n
  have hq : q (s + n • c) := hmem s hs
  have hle : (s + n • c) E ≤ ⨆ (t) (_ : q t), t E := le_iSup₂ (f := fun t (_ : q t) => t E) _ hq
  have : (n : ℝ≥0∞) * c E ≤ (s + n • c) E := by
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    exact le_add_self
  exact absurd (this.trans hle) (not_le.2 hn)

/-- **Proposition 3.12(2)**: the empty focus `false` is bounded. -/
theorem isBounded_false : IsBounded (fun _ => False : MonoidFocus (W → ℝ≥0∞)) := fun _ => by
  simp

theorem zero_mem_absorbed (q : MonoidFocus (W → ℝ≥0∞)) : (0 : W → ℝ≥0∞) ∈ q.absorbed :=
  q.absorbedSubmonoid.zero_mem

/-- **Proposition 3.12(3)** (LOG-025): `F_fin` absorbs exactly `F_fin`. -/
theorem absorbed_finFocus : (finFocus : MonoidFocus (W → ℝ≥0∞)).absorbed = {s | finFocus s} := by
  ext c
  refine ⟨fun hc => ?_, fun hc s hs => ?_⟩
  · have h0 : finFocus (0 : W → ℝ≥0∞) := by
      show aug (0 : W → ℝ≥0∞) < ∞
      rw [aug_eq_zero_iff.2 rfl]
      exact ENNReal.zero_lt_top
    have h : aug (0 + c) < ∞ := hc 0 h0
    rwa [zero_add] at h
  · change aug (s + c) < ∞
    rw [aug_add]
    exact ENNReal.add_lt_top.2 ⟨hs, hc⟩

/-- A focus that absorbs only `ζ` is not absorbing. -/
theorem not_isAbsorbing_of_absorbed_eq {q : MonoidFocus (W → ℝ≥0∞)} (h : q.absorbed = {0}) :
    ¬ q.IsAbsorbing := fun ⟨c, hc, hc0⟩ => hc0 (by rw [h] at hc; exact hc)

/-- A focus that accepts scalars with arbitrarily large weights at `e` is not bounded. -/
theorem not_isBounded_of_forall_nat {q : MonoidFocus (W → ℝ≥0∞)} (e : W)
    (h : ∀ n : ℕ, ∃ t, q t ∧ (n : ℝ≥0∞) ≤ t e) : ¬ IsBounded q := fun hb => by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hb e).ne
  obtain ⟨t, ht, hle⟩ := h n
  exact absurd (hle.trans (le_iSup₂ (f := fun t (_ : q t) => t e) t ht)) (not_le.2 hn)

/-! ### The foci that need the empty configuration -/

variable [DecidableEq W]

/-- `[ ] ≠ 0`. -/
theorem single_one_ne_zero (e : W) : (Pi.single e 1 : W → ℝ≥0∞) ≠ 0 := fun h =>
  (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) (by simpa using congrFun h e)

theorem aug_single (e : W) (c : ℝ≥0∞) : aug (Pi.single e c) = c := by
  rw [aug, tsum_eq_single e fun E hE => by simp [hE], Pi.single_eq_same]

theorem single_ne_top (e : W) {c : ℝ≥0∞} (hc : c ≠ ∞) (E : W) :
    (Pi.single e c : W → ℝ≥0∞) E ≠ ∞ := by
  rw [Pi.single_apply]
  split_ifs
  · exact hc
  · exact ENNReal.zero_ne_top

/-- A scalar that is zero away from `e` is a multiple of `[ ]`. -/
theorem eq_single_of_forall_ne {e : W} {c : W → ℝ≥0∞} (h : ∀ E, E ≠ e → c E = 0) :
    c = Pi.single e (c e) := by
  funext E
  by_cases hE : E = e
  · rw [hE, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hE, h E hE]

/-- `F_e` (Definition 3.2): the scalar `[ ]`. -/
def eFocus (e : W) : MonoidFocus (W → ℝ≥0∞) := fun s => s = Pi.single e 1

/-- `F_GoI` (Definition 3.2): `0 < s([ ]) < ∞`. -/
def goiFocus (e : W) : MonoidFocus (W → ℝ≥0∞) := fun s => 0 < s e ∧ s e < ∞

/-- `F_set` (Definition 3.2): `s = λ [ ]` for some `λ ∈ (0, ∞]`. -/
def setFocus (e : W) : MonoidFocus (W → ℝ≥0∞) := fun s => ∃ c, 0 < c ∧ s = Pi.single e c

/-- `F_+` (before Proposition 3.12): `s = n [ ]` for an integer `n ≥ 1`, or `s = [nil]`. -/
def plusFocus (e nil : W) : MonoidFocus (W → ℝ≥0∞) :=
  fun s => (∃ n : ℕ, 1 ≤ n ∧ s = Pi.single e (n : ℝ≥0∞)) ∨ s = Pi.single nil 1

/-- `F_pow` (before Proposition 3.12): `s = 2^n [ ]` for an integer `n ≥ 0`. -/
def powFocus (e : W) : MonoidFocus (W → ℝ≥0∞) := fun s => ∃ n : ℕ, s = Pi.single e (2 ^ n)

/-- Paper III's `G`: `s([ ]) < ∞`. -/
def finiteAtE (e : W) : Set (W → ℝ≥0∞) := {s | s e < ∞}

/-- Paper III's `M`: the multiples `λ [ ]` of `[ ]`, with `λ ∈ [0, ∞]`. -/
def multiples (e : W) : Set (W → ℝ≥0∞) := {s | ∃ c, s = Pi.single e c}

omit [DecidableEq W] in
/-- **Proposition 3.12(2)**: the empty focus `false` is absorbing, as it absorbs every scalar. -/
theorem isAbsorbing_false (e : W) :
    MonoidFocus.IsAbsorbing (fun _ => False : MonoidFocus (W → ℝ≥0∞)) := by
  classical
  exact ⟨Pi.single e 1, fun _ h => h.elim, single_one_ne_zero e⟩

/-! ### Proposition 3.12(3): the absorbed scalars -/

/-- **Proposition 3.12(3)** (LOG-025): `F_e` absorbs only `ζ`. -/
theorem absorbed_eFocus (e : W) : (eFocus e).absorbed = {0} := by
  ext c
  exact ⟨fun hc => eq_zero_of_add_eq_self (single_ne_top e ENNReal.one_ne_top) (hc _ rfl),
    fun hc => (mem_singleton_iff.1 hc) ▸ zero_mem_absorbed _⟩

omit [DecidableEq W] in
/-- **Proposition 3.12(3)**: `F_1` absorbs only `ζ`. -/
theorem absorbed_oneFocus (e : W) : (oneFocus : MonoidFocus (W → ℝ≥0∞)).absorbed = {0} := by
  classical
  ext c
  refine ⟨fun hc => ?_, fun hc => (mem_singleton_iff.1 hc) ▸ zero_mem_absorbed _⟩
  have h : aug (Pi.single e 1 + c) = 1 := hc _ (aug_single e 1)
  rw [aug_add, aug_single] at h
  exact aug_eq_zero_iff.1
    ((ENNReal.add_right_inj ENNReal.one_ne_top).1 (h.trans (add_zero 1).symm))

omit [DecidableEq W] in
/-- **Proposition 3.12(3)**: `F_GoI` absorbs exactly `G`. -/
theorem absorbed_goiFocus (e : W) : (goiFocus e).absorbed = finiteAtE e := by
  classical
  ext c
  refine ⟨fun hc => ?_, fun hc s hs => ?_⟩
  · have h := (hc (Pi.single e 1) (by simp [goiFocus])).2
    rw [Pi.add_apply, Pi.single_eq_same] at h
    exact (ENNReal.add_lt_top.1 h).2
  · refine ⟨hs.1.trans_le (by rw [Pi.add_apply]; exact le_self_add), ?_⟩
    rw [Pi.add_apply]
    exact ENNReal.add_lt_top.2 ⟨hs.2, hc⟩

/-- **Proposition 3.12(3)**: `F_set` absorbs exactly `M`. -/
theorem absorbed_setFocus (e : W) : (setFocus e).absorbed = multiples e := by
  ext c
  refine ⟨fun hc => ?_, fun hc s hs => ?_⟩
  · obtain ⟨μ, -, hμ⟩ := hc (Pi.single e 1) ⟨1, one_pos, rfl⟩
    refine ⟨c e, eq_single_of_forall_ne fun E hE => ?_⟩
    have h := congrFun hμ E
    rwa [Pi.add_apply, Pi.single_eq_of_ne hE, Pi.single_eq_of_ne hE, zero_add] at h
  · obtain ⟨μ, hμ, rfl⟩ := hs
    obtain ⟨c', rfl⟩ := hc
    refine ⟨μ + c', hμ.trans_le le_self_add, ?_⟩
    rw [Pi.single_add]

/-- **Proposition 3.12(3)**: `F_+` absorbs only `ζ`. -/
theorem absorbed_plusFocus {e nil : W} (hne : nil ≠ e) : (plusFocus e nil).absorbed = {0} := by
  ext c
  refine ⟨fun hc => ?_, fun hc => (mem_singleton_iff.1 hc) ▸ zero_mem_absorbed _⟩
  rcases hc (Pi.single nil 1) (Or.inr rfl) with ⟨n, -, hn⟩ | h
  · have h := congrFun hn nil
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h
    exact absurd (add_eq_zero.1 h).1 one_ne_zero
  · exact eq_zero_of_add_eq_self (single_ne_top nil ENNReal.one_ne_top) h

/-- **Proposition 3.12(3)**: `F_pow` absorbs only `ζ`. A scalar `c` that `F_pow` absorbs has
`1 + c([ ]) = 2^m` and `2 + c([ ]) = 2^m'`, so `2^m' = 2^m + 1`, which forces `m = 0`. -/
theorem absorbed_powFocus (e : W) : (powFocus e).absorbed = {0} := by
  ext c
  refine ⟨fun hc => ?_, fun hc => (mem_singleton_iff.1 hc) ▸ zero_mem_absorbed _⟩
  obtain ⟨m, hm⟩ := hc (Pi.single e 1) ⟨0, by rw [pow_zero]⟩
  obtain ⟨m', hm'⟩ := hc (Pi.single e 2) ⟨1, by rw [pow_one]⟩
  have hoff : ∀ E, E ≠ e → c E = 0 := fun E hE => by
    have h := congrFun hm E
    rwa [Pi.add_apply, Pi.single_eq_of_ne hE, Pi.single_eq_of_ne hE, zero_add] at h
  have h1 : 1 + c e = 2 ^ m := by
    have h := congrFun hm e
    rwa [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same] at h
  have h2 : 2 + c e = 2 ^ m' := by
    have h := congrFun hm' e
    rwa [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same] at h
  have hE : (2 : ℝ≥0∞) ^ m' = 2 ^ m + 1 := by
    rw [← h2, ← h1]
    ring
  have hN : 2 ^ m' = 2 ^ m + 1 := by exact_mod_cast hE
  have hm0 : m = 0 := by
    by_contra hm0
    have hev : Even (2 ^ m) := Nat.even_pow.2 ⟨even_two, hm0⟩
    have hm'0 : m' = 0 := by
      by_contra h
      have hev' : Even (2 ^ m') := Nat.even_pow.2 ⟨even_two, h⟩
      rw [hN] at hev'
      exact (Nat.not_even_iff_odd.2 hev.add_one) hev'
    rw [hm'0, pow_zero] at hN
    exact pow_ne_zero m two_ne_zero (by omega)
  rw [hm0, pow_zero] at h1
  have hce : c e = 0 :=
    (ENNReal.add_right_inj ENNReal.one_ne_top).1 (h1.trans (add_zero 1).symm)
  rw [eq_single_of_forall_ne hoff, hce, Pi.single_zero]
  exact mem_singleton _

/-! ### Proposition 3.12(3): the classes -/

/-- **Proposition 3.12(3)** (Paper III (Logic) at main bf83d994, LOG-025), the classes: `F_e` and
`F_1` are bounded and not absorbing; `F_fin`, `F_GoI` and `F_set` are absorbing; `F_+` and
`F_pow` are neither bounded nor absorbing. With Proposition 3.12(2), the absorbing ones are not
bounded, as they accept `[ ]`. -/
theorem classes {e nil : W} (hne : nil ≠ e) :
    (IsBounded (eFocus e) ∧ ¬ (eFocus e).IsAbsorbing) ∧
      (IsBounded (oneFocus : MonoidFocus (W → ℝ≥0∞)) ∧
        ¬ (oneFocus : MonoidFocus (W → ℝ≥0∞)).IsAbsorbing) ∧
      ((finFocus : MonoidFocus (W → ℝ≥0∞)).IsAbsorbing ∧
        ¬ IsBounded (finFocus : MonoidFocus (W → ℝ≥0∞))) ∧
      ((goiFocus e).IsAbsorbing ∧ ¬ IsBounded (goiFocus e)) ∧
      ((setFocus e).IsAbsorbing ∧ ¬ IsBounded (setFocus e)) ∧
      (¬ IsBounded (plusFocus e nil) ∧ ¬ (plusFocus e nil).IsAbsorbing) ∧
      (¬ IsBounded (powFocus e) ∧ ¬ (powFocus e).IsAbsorbing) := by
  have hf1 : finFocus (Pi.single e 1 : W → ℝ≥0∞) := by
    show aug (Pi.single e 1) < ∞
    rw [aug_single]
    exact ENNReal.one_lt_top
  have h1 : Pi.single e 1 ∈ (finFocus : MonoidFocus (W → ℝ≥0∞)).absorbed := by
    rw [absorbed_finFocus]
    exact hf1
  have hfin : (finFocus : MonoidFocus (W → ℝ≥0∞)).IsAbsorbing := ⟨_, h1, single_one_ne_zero e⟩
  have hgoi : (goiFocus e).IsAbsorbing := ⟨Pi.single e 1, by
    rw [absorbed_goiFocus]
    show (Pi.single e 1 : W → ℝ≥0∞) e < ∞
    rw [Pi.single_eq_same]
    exact ENNReal.one_lt_top, single_one_ne_zero e⟩
  have hset : (setFocus e).IsAbsorbing :=
    ⟨Pi.single e 1, by rw [absorbed_setFocus]; exact ⟨1, rfl⟩, single_one_ne_zero e⟩
  refine ⟨⟨fun E => ?_, not_isAbsorbing_of_absorbed_eq (absorbed_eFocus e)⟩,
    ⟨fun E => ?_, not_isAbsorbing_of_absorbed_eq (absorbed_oneFocus e)⟩,
    ⟨hfin, not_isBounded_of_isAbsorbing hf1 hfin⟩,
    ⟨hgoi, not_isBounded_of_isAbsorbing (s := Pi.single e 1)
      (by simp [goiFocus]) hgoi⟩,
    ⟨hset, not_isBounded_of_isAbsorbing (s := Pi.single e 1) ⟨1, one_pos, rfl⟩ hset⟩,
    ⟨not_isBounded_of_forall_nat e fun n => ⟨Pi.single e ((n + 1 : ℕ) : ℝ≥0∞),
      Or.inl ⟨n + 1, Nat.le_add_left 1 n, rfl⟩, by simp⟩,
      not_isAbsorbing_of_absorbed_eq (absorbed_plusFocus hne)⟩,
    ⟨not_isBounded_of_forall_nat e fun n => ⟨Pi.single e (2 ^ n), ⟨n, rfl⟩, by
      rw [Pi.single_eq_same]
      exact_mod_cast Nat.lt_two_pow_self.le⟩,
      not_isAbsorbing_of_absorbed_eq (absorbed_powFocus e)⟩⟩
  · refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_) ENNReal.one_lt_top
    rw [show t = Pi.single e 1 from ht, Pi.single_apply]
    split_ifs <;> simp
  · refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_) ENNReal.one_lt_top
    exact (le_aug t E).trans (le_of_eq ht)

/-- **Proposition 3.14(1)** (LOG-027), last claim, with `F_+` and `F_pow`: the seven foci reject
`s_∞`; for `F_set` this needs a configuration other than `[ ]`. -/
theorem rejects_top {e nil : W} (hne : nil ≠ e) :
    ¬ finFocus (⊤ : W → ℝ≥0∞) ∧ ¬ oneFocus (⊤ : W → ℝ≥0∞) ∧ ¬ eFocus e ⊤ ∧
      ¬ goiFocus e ⊤ ∧ ¬ setFocus e ⊤ ∧ ¬ plusFocus e nil ⊤ ∧ ¬ powFocus e ⊤ := by
  have haug : aug (⊤ : W → ℝ≥0∞) = ∞ := top_le_iff.1 (le_aug (⊤ : W → ℝ≥0∞) e)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun ⟨c, _, h⟩ => ?_,
    fun h => ?_, fun ⟨n, h⟩ => ?_⟩
  · exact (show aug (⊤ : W → ℝ≥0∞) < ∞ from h).ne haug
  · exact ENNReal.top_ne_one (haug.symm.trans h)
  · have := congrFun h e
    rw [Pi.single_eq_same] at this
    exact ENNReal.top_ne_one this
  · exact (lt_irrefl _ h.2)
  · have := congrFun h nil
    rw [Pi.single_eq_of_ne hne] at this
    exact ENNReal.top_ne_zero this
  · rcases h with ⟨n, -, h⟩ | h
    · have := congrFun h e
      rw [Pi.single_eq_same] at this
      exact ENNReal.top_ne_natCast n this
    · have := congrFun h nil
      rw [Pi.single_eq_same] at this
      exact ENNReal.top_ne_one this
  · have := congrFun h e
    rw [Pi.single_eq_same] at this
    exact (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) this.symm

/-- `F_e`, `F_1`, `F_+` and `F_pow` reject `ζ`, the scalar `0` (Proposition 3.14(3), LOG-027). -/
theorem rejects_zero (e nil : W) :
    ¬ eFocus e 0 ∧ ¬ (oneFocus : MonoidFocus (W → ℝ≥0∞)) 0 ∧ ¬ plusFocus e nil 0 ∧
      ¬ powFocus e 0 := by
  refine ⟨fun h => single_one_ne_zero e h.symm, fun h => ?_, fun h => ?_, fun ⟨n, h⟩ => ?_⟩
  · have h0 : aug (0 : W → ℝ≥0∞) = 0 := aug_eq_zero_iff.2 rfl
    exact (zero_ne_one : (0 : ℝ≥0∞) ≠ 1) (h0.symm.trans h)
  · rcases h with ⟨n, hn, h⟩ | h
    · have h' := congrFun h e
      rw [Pi.zero_apply, Pi.single_eq_same] at h'
      have : n = 0 := by exact_mod_cast h'.symm
      omega
    · have h' := congrFun h nil
      rw [Pi.zero_apply, Pi.single_eq_same] at h'
      exact (zero_ne_one : (0 : ℝ≥0∞) ≠ 1) h'
  · have h' := congrFun h e
    rw [Pi.zero_apply, Pi.single_eq_same] at h'
    exact pow_ne_zero n (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) h'.symm

/-! ### The five foci read two numbers -/

/-- The *two readings* of a scalar `s`: the weight `s([ ])` of `[ ]`, and the total weight of the
other configurations without literals. -/
noncomputable def readings (e : W) (s : W → ℝ≥0∞) : ℝ≥0∞ × ℝ≥0∞ :=
  (s e, ∑' E, if E = e then 0 else s E)

theorem aug_eq_readings (e : W) (s : W → ℝ≥0∞) : aug s = (readings e s).1 + (readings e s).2 := by
  classical
  unfold aug readings
  convert tsum_eq_add_tsum_ite (f := s) e using 3
  funext E
  congr

theorem readings_add (e : W) (s t : W → ℝ≥0∞) : readings e (s + t) = readings e s + readings e t := by
  refine Prod.ext rfl ?_
  change (∑' E, if E = e then 0 else (s E + t E)) =
    (∑' E, if E = e then 0 else s E) + ∑' E, if E = e then 0 else t E
  rw [← tsum_add]
  congr 1
  funext E
  split_ifs <;> simp

/-- The two readings form an additive map from the scalars to `[0, ∞]²`. -/
noncomputable def readingsHom (e : W) : (W → ℝ≥0∞) →+ ℝ≥0∞ × ℝ≥0∞ where
  toFun := readings e
  map_zero' := by
    refine Prod.ext rfl ?_
    change (∑' E, if E = e then (0 : ℝ≥0∞) else 0) = 0
    simp
  map_add' := readings_add e

theorem readings_snd_eq_zero_iff {e : W} {s : W → ℝ≥0∞} :
    (readings e s).2 = 0 ↔ ∀ E, E ≠ e → s E = 0 := by
  change (∑' E, if E = e then 0 else s E) = 0 ↔ _
  rw [tsum_eq_zero_iff]
  refine ⟨fun h E hE => by simpa [hE] using h E, fun h E => ?_⟩
  split_ifs with hE
  · rfl
  · exact h E hE

theorem eq_single_iff {e : W} {s : W → ℝ≥0∞} {c : ℝ≥0∞} :
    s = Pi.single e c ↔ readings e s = (c, 0) := by
  constructor
  · rintro rfl
    refine Prod.ext ?_ (readings_snd_eq_zero_iff.2 fun E hE => by rw [Pi.single_eq_of_ne hE])
    change (Pi.single e c : W → ℝ≥0∞) e = c
    rw [Pi.single_eq_same]
  · intro h
    rw [eq_single_of_forall_ne (readings_snd_eq_zero_iff.1 (congrArg Prod.snd h))]
    rw [show s e = c from congrArg Prod.fst h]

/-- **The five foci read two numbers** (Definition 3.2, LOG-015): each of the five foci, `F_pow`,
`G` and `M` is a predicate on the two readings `readings e s = (a, b)` of a scalar: `F_fin` is
`a + b < ∞`, `F_1` is `a + b = 1`, `F_e` is `(a, b) = (1, 0)`, `F_GoI` is `0 < a < ∞`, `F_set`
is `0 < a` and `b = 0`, `F_pow` is `a = 2^n` and `b = 0`, `G` is `a < ∞` and `M` is `b = 0`. -/
theorem foci_iff_readings (e : W) (s : W → ℝ≥0∞) :
    (finFocus s ↔ (readings e s).1 + (readings e s).2 < ∞) ∧
      (oneFocus s ↔ (readings e s).1 + (readings e s).2 = 1) ∧
      (eFocus e s ↔ readings e s = (1, 0)) ∧
      (goiFocus e s ↔ 0 < (readings e s).1 ∧ (readings e s).1 < ∞) ∧
      (setFocus e s ↔ 0 < (readings e s).1 ∧ (readings e s).2 = 0) ∧
      (powFocus e s ↔ (∃ n : ℕ, (readings e s).1 = 2 ^ n) ∧ (readings e s).2 = 0) ∧
      (s ∈ finiteAtE e ↔ (readings e s).1 < ∞) ∧
      (s ∈ multiples e ↔ (readings e s).2 = 0) := by
  have hsingle : ∀ c, s = Pi.single e c ↔ (readings e s).1 = c ∧ (readings e s).2 = 0 := fun c => by
    rw [eq_single_iff, Prod.ext_iff]
  refine ⟨by rw [← aug_eq_readings]; rfl, by rw [← aug_eq_readings]; rfl, eq_single_iff, Iff.rfl,
    ⟨fun ⟨c, hc, h⟩ => ?_, fun ⟨h1, h2⟩ => ⟨s e, h1, (hsingle _).2 ⟨rfl, h2⟩⟩⟩,
    ⟨fun ⟨n, h⟩ => ⟨⟨n, ((hsingle _).1 h).1⟩, ((hsingle _).1 h).2⟩,
      fun ⟨⟨n, h1⟩, h2⟩ => ⟨n, (hsingle _).2 ⟨h1, h2⟩⟩⟩, Iff.rfl,
    ⟨fun ⟨c, h⟩ => ((hsingle c).1 h).2, fun h => ⟨s e, (hsingle _).2 ⟨rfl, h⟩⟩⟩⟩
  obtain ⟨h1, h2⟩ := (hsingle c).1 h
  exact ⟨h1 ▸ hc, h2⟩

/-- `F_+` does not read two numbers: with a third configuration `nil'`, the scalars `[nil]` and
`[nil']` have the same readings `(0, 1)`, and `F_+` accepts the first and rejects the second. -/
theorem plusFocus_reads_more {e nil nil' : W} (hne : nil ≠ e) (hne' : nil' ≠ e)
    (hnil : nil' ≠ nil) :
    readings e (Pi.single nil 1) = readings e (Pi.single nil' 1) ∧ plusFocus e nil (Pi.single nil 1) ∧
      ¬ plusFocus e nil (Pi.single nil' 1) := by
  have hs : ∀ x : W, x ≠ e → readings e (Pi.single x 1) = (0, 1) := fun x hx => by
    refine Prod.ext (by change (Pi.single x 1 : W → ℝ≥0∞) e = 0; rw [Pi.single_eq_of_ne hx.symm]) ?_
    change (∑' E, if E = e then 0 else (Pi.single x 1 : W → ℝ≥0∞) E) = 1
    rw [tsum_eq_single x fun E hE => by split_ifs <;> simp [hE]]
    simp [hx]
  refine ⟨by rw [hs nil hne, hs nil' hne'], Or.inr rfl, ?_⟩
  rintro (⟨n, -, h⟩ | h)
  · have h' := congrFun h nil'
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne'] at h'
    exact one_ne_zero h'
  · have h' := congrFun h nil'
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hnil] at h'
    exact one_ne_zero h'

end Weights

/-! ### For `Prog` -/

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {M : Type w} [AddCommMonoid M]

/-- The series of a composite of scalars is the sum of their series. -/
theorem series_comp (s t : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)) :
    Hom.series (s ≫ t) = Hom.series s + Hom.series t :=
  scalar_comp_series s t

/-- Every series over no symbols is the series of a scalar. -/
theorem exists_series_eq (σ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) :
    ∃ s : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series), Hom.series s = σ :=
  ⟨⟨σ, fun a => by rcases a with a | a <;> exact PEmpty.elim a⟩, rfl⟩

/-- **The absorbed scalars of `Prog`** at the focus that a monoid focus `P` gives along an additive
equivalence `φ` from the series over no symbols (Definition 3.7, LOG-020): the scalars whose
image `P` absorbs. -/
theorem mem_absorbed_focusOf_iff (φ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) ≃+ M)
    (P : MonoidFocus M) (c : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)) :
    c ∈ (focusOf (P ∘ φ)).absorbed ↔ φ (Hom.series c) ∈ P.absorbed := by
  refine ⟨fun hc m hm => ?_, fun hc s hs => ?_⟩
  · obtain ⟨s, hs⟩ := exists_series_eq (φ.symm m)
    have h := hc s (show P (φ (Hom.series s)) by rwa [hs, AddEquiv.apply_symm_apply])
    change P (φ (Hom.series (s ≫ c))) at h
    rwa [series_comp, map_add, hs, AddEquiv.apply_symm_apply] at h
  · change P (φ (Hom.series (s ≫ c)))
    rw [series_comp, map_add]
    exact hc _ hs

/-- **`Prog`'s focus is absorbing exactly when the monoid focus is** (Definition 3.7,
LOG-020). -/
theorem isAbsorbing_focusOf_iff (φ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) ≃+ M)
    (P : MonoidFocus M) : (focusOf (P ∘ φ)).IsAbsorbing ↔ P.IsAbsorbing := by
  have hid : Hom.series (𝟙 (𝟙_ (Prog Series))) = 0 := id_unit_series
  refine ⟨fun ⟨c, hc, hc1⟩ => ⟨φ (Hom.series c), (mem_absorbed_focusOf_iff φ P c).1 hc,
    fun h0 => hc1 (hom_ext ?_)⟩, fun ⟨m, hm, hm0⟩ => ?_⟩
  · rw [hid]
    exact φ.injective (h0.trans (map_zero φ).symm)
  · obtain ⟨c, hc⟩ := exists_series_eq (φ.symm m)
    refine ⟨c, (mem_absorbed_focusOf_iff φ P c).2 (by rwa [hc, AddEquiv.apply_symm_apply]),
      fun h1 => hm0 ?_⟩
    rw [← AddEquiv.apply_symm_apply φ m, ← hc, h1, hid, map_zero]

/-- **Proposition 3.12(3)** (Paper III (Logic) at main bf83d994, LOG-025) for `Prog`: when a monoid
focus absorbs only `0`, `Prog`'s focus absorbs only `ζ`, the identity of `I`. With
`Weights.absorbed_eFocus`, `Weights.absorbed_oneFocus`, `Weights.absorbed_plusFocus` and
`Weights.absorbed_powFocus` this gives the column of `{ζ}` in the table of Proposition 3.12(3), and
with `Weights.classes` the classes of the seven foci, for `Prog` over any model with an additive
equivalence from its scalars to `W → ℝ≥0∞`. -/
theorem absorbed_focusOf_eq_id_iff (φ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) ≃+ M)
    (P : MonoidFocus M) :
    (focusOf (P ∘ φ)).absorbed = {𝟙 _} ↔ P.absorbed = {0} := by
  rw [Focus.absorbed_eq_singleton_iff, isAbsorbing_focusOf_iff]
  exact ⟨fun h => Set.eq_singleton_iff_unique_mem.2 ⟨P.absorbedSubmonoid.zero_mem,
    fun c hc => by_contra fun hc0 => h ⟨c, hc, hc0⟩⟩,
    fun h ⟨c, hc, hc0⟩ => hc0 (by rw [h] at hc; exact hc)⟩

section Weighted

open CompatibleType

variable {W : Type w} (φ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) ≃+ (W → ℝ≥0∞))

/-- **`s_∞` in `Prog`** (Lemma 2.13(2), LOG-013): the scalar that `φ` sends to the weight `∞`
everywhere absorbs every scalar. -/
theorem exists_infinity : ∃ z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series),
    φ (Hom.series z) = ⊤ ∧ ∀ s, z ≫ s = z := by
  obtain ⟨z, hz⟩ := exists_series_eq (φ.symm ⊤)
  refine ⟨z, by rw [hz, AddEquiv.apply_symm_apply], fun s => hom_ext (φ.injective ?_)⟩
  rw [series_comp, map_add, hz, AddEquiv.apply_symm_apply, Weights.top_add]

theorem ne_id_of_eq_top [Nonempty W] {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)}
    (hz : φ (Hom.series z) = ⊤) : z ≠ 𝟙 _ := fun h => by
  have hid : Hom.series (𝟙 (𝟙_ (Prog Series))) = 0 := id_unit_series
  rw [h, hid, map_zero] at hz
  exact Weights.top_ne_zero hz.symm

include φ in
/-- **Zero-sum-free** (Lemma 2.13(1), LOG-013): the scalars of `Prog` are zero-sum-free when they
are weights. -/
theorem eq_id_of_comp_eq_id (a b : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)) (h : a ≫ b = 𝟙 _) :
    a = 𝟙 _ := by
  have hid : Hom.series (𝟙 (𝟙_ (Prog Series))) = 0 := id_unit_series
  have h' : φ (Hom.series a) + φ (Hom.series b) = 0 := by
    rw [← map_add, ← series_comp, h, hid, map_zero]
  apply hom_ext
  rw [hid]
  apply φ.injective
  rw [map_zero]
  funext E
  exact (add_eq_zero.1 (congrFun h' E)).1

/-- The focus of `Prog` that a monoid focus `P` on the weights gives along `φ` accepts the
identity `ζ` exactly when `P` accepts `0`. -/
theorem focusOf_id_iff (P : MonoidFocus (W → ℝ≥0∞)) :
    focusOf (P ∘ φ) (𝟙 (𝟙_ (Prog Series))) ↔ P 0 := by
  have hid : Hom.series (𝟙 (𝟙_ (Prog Series))) = 0 := id_unit_series
  change P (φ (Hom.series (𝟙 (𝟙_ (Prog Series))))) ↔ P 0
  rw [hid, map_zero]

/-- **Proposition 3.14(1)** (Paper III (Logic) at main bf83d994, LOG-027) for `Prog`: at a focus
that rejects `s_∞`, `false` is closed on the points and on the tests of every interface. -/
theorem isClosed_empty_focusOf (P : MonoidFocus (W → ℝ≥0∞)) (hP : ¬ P ⊤) (R : Prog Series) :
    (focusOf (P ∘ φ)).IsClosed (∅ : Set (𝟙_ (Prog Series) ⟶ R)) ∧
      (focusOf (P ∘ φ)).IsTestClosed (∅ : Set (R ⟶ 𝟙_ (Prog Series))) := by
  obtain ⟨z, hzφ, hz⟩ := exists_infinity φ
  exact isClosed_empty_of_not _ hz (fun h => hP (hzφ ▸ h)) R

/-- **Example 4.4** (LOG-031), last claim, for `Prog`: at a focus that rejects `s_∞`,
`(I, false, false)` is an interval type and not a tight one. -/
theorem isInterval_not_isTight_focusOf (P : MonoidFocus (W → ℝ≥0∞)) (hP : ¬ P ⊤) :
    IsInterval (focusOf (P ∘ φ)) (ofTests (focusOf (P ∘ φ)) (𝟙_ (Prog Series)) ∅) ∧
      ¬ IsTight (focusOf (P ∘ φ)) (ofTests (focusOf (P ∘ φ)) (𝟙_ (Prog Series)) ∅) := by
  obtain ⟨z, hzφ, hz⟩ := exists_infinity φ
  exact isInterval_not_isTight_ofTests_empty _ hz (fun h => hP (hzφ ▸ h))

/-- **Proposition 3.14(3)** (LOG-027) for `Prog`: at a focus that rejects `ζ` and absorbs only
`ζ`, the closed predicates `{ζ}` and `q` on `I` have the join `true`, and their union is closed
neither on the points nor on the tests. -/
theorem not_isClosed_union_focusOf [Nonempty W] (P : MonoidFocus (W → ℝ≥0∞)) (hP0 : ¬ P 0)
    (hP : P.absorbed = {0}) :
    (focusOf (P ∘ φ)).closure ({𝟙 _} ∪ (focusOf (P ∘ φ)).accepted) = univ ∧
      ¬ (focusOf (P ∘ φ)).IsClosed ({𝟙 _} ∪ (focusOf (P ∘ φ)).accepted) ∧
      ¬ (focusOf (P ∘ φ)).IsTestClosed ({𝟙 _} ∪ (focusOf (P ∘ φ)).accepted) := by
  obtain ⟨z, hzφ, -⟩ := exists_infinity φ
  exact not_isClosed_union _ (eq_id_of_comp_eq_id φ) ⟨z, ne_id_of_eq_top φ hzφ⟩
    (fun h => hP0 ((focusOf_id_iff φ P).1 h))
    (fun h => Weights.not_isAbsorbing_of_absorbed_eq hP ((isAbsorbing_focusOf_iff φ P).1 h))

/-- **Theorem 4.7(3)(a)** (LOG-034) for `Prog`: at a focus that rejects `ζ` and absorbs only `ζ`,
the inclusion of the interval types into the compatible types has neither a left nor a right
adjoint. -/
theorem no_adjoint_focusOf [Nonempty W] (P : MonoidFocus (W → ℝ≥0∞)) (hP0 : ¬ P 0)
    (hP : P.absorbed = {0}) :
    ¬ (IsInterval (focusOf (P ∘ φ))).ι.IsRightAdjoint ∧
      ¬ (IsInterval (focusOf (P ∘ φ))).ι.IsLeftAdjoint := by
  obtain ⟨z, hzφ, hz⟩ := exists_infinity φ
  have h := no_adjoint_of_not_isAbsorbing _ hz (ne_id_of_eq_top φ hzφ) (eq_id_of_comp_eq_id φ)
    (fun h => hP0 ((focusOf_id_iff φ P).1 h))
    (fun h => Weights.not_isAbsorbing_of_absorbed_eq hP ((isAbsorbing_focusOf_iff φ P).1 h))
  exact h.2.2

variable [DecidableEq W]

/-- **Proposition 3.14(1)** and **Example 4.4** at the seven foci, for `Prog`: each rejects `s_∞`,
so `false` is closed on the points and on the tests of every interface, and `(I, false, false)` is
an interval type and not a tight one. -/
theorem sevenFoci {e nil : W} (hne : nil ≠ e) :
    ∀ P ∈ ({Weights.finFocus, Weights.oneFocus, Weights.eFocus e, Weights.goiFocus e,
      Weights.setFocus e, Weights.plusFocus e nil, Weights.powFocus e} :
        Set (MonoidFocus (W → ℝ≥0∞))),
      (∀ R : Prog Series, (focusOf (P ∘ φ)).IsClosed (∅ : Set (𝟙_ (Prog Series) ⟶ R)) ∧
        (focusOf (P ∘ φ)).IsTestClosed (∅ : Set (R ⟶ 𝟙_ (Prog Series)))) ∧
      IsInterval (focusOf (P ∘ φ)) (ofTests (focusOf (P ∘ φ)) (𝟙_ (Prog Series)) ∅) ∧
      ¬ IsTight (focusOf (P ∘ φ)) (ofTests (focusOf (P ∘ φ)) (𝟙_ (Prog Series)) ∅) := by
  have h := Weights.rejects_top hne
  have key : ∀ P : MonoidFocus (W → ℝ≥0∞), ¬ P ⊤ →
      (∀ R : Prog Series, (focusOf (P ∘ φ)).IsClosed (∅ : Set (𝟙_ (Prog Series) ⟶ R)) ∧
        (focusOf (P ∘ φ)).IsTestClosed (∅ : Set (R ⟶ 𝟙_ (Prog Series)))) ∧
      IsInterval (focusOf (P ∘ φ)) (ofTests (focusOf (P ∘ φ)) (𝟙_ (Prog Series)) ∅) ∧
      ¬ IsTight (focusOf (P ∘ φ)) (ofTests (focusOf (P ∘ φ)) (𝟙_ (Prog Series)) ∅) :=
    fun P hP => ⟨isClosed_empty_focusOf φ P hP, isInterval_not_isTight_focusOf φ P hP⟩
  rintro P (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [key _ h.1, key _ h.2.1, key _ h.2.2.1, key _ h.2.2.2.1, key _ h.2.2.2.2.1,
    key _ h.2.2.2.2.2.1, key _ h.2.2.2.2.2.2]

/-- **Proposition 3.14(3)** and **Theorem 4.7(3)(a)** at `F_e`, `F_1`, `F_+` and `F_pow`, for
`Prog`: `{ζ} ∪ q` has the closure `true` and is closed neither on the points nor on the tests of
`I`, and the inclusion of the interval types into the compatible types has neither a left nor a
right adjoint. -/
theorem fourFoci {e nil : W} (hne : nil ≠ e) :
    ∀ P ∈ ({Weights.eFocus e, Weights.oneFocus, Weights.plusFocus e nil, Weights.powFocus e} :
        Set (MonoidFocus (W → ℝ≥0∞))),
      ((focusOf (P ∘ φ)).closure ({𝟙 _} ∪ (focusOf (P ∘ φ)).accepted) = univ ∧
        ¬ (focusOf (P ∘ φ)).IsClosed ({𝟙 _} ∪ (focusOf (P ∘ φ)).accepted) ∧
        ¬ (focusOf (P ∘ φ)).IsTestClosed ({𝟙 _} ∪ (focusOf (P ∘ φ)).accepted)) ∧
      ¬ (IsInterval (focusOf (P ∘ φ))).ι.IsRightAdjoint ∧
      ¬ (IsInterval (focusOf (P ∘ φ))).ι.IsLeftAdjoint := by
  have : Nonempty W := ⟨e⟩
  have h0 := Weights.rejects_zero e nil
  have key : ∀ P : MonoidFocus (W → ℝ≥0∞), ¬ P 0 → P.absorbed = {0} →
      ((focusOf (P ∘ φ)).closure ({𝟙 _} ∪ (focusOf (P ∘ φ)).accepted) = univ ∧
        ¬ (focusOf (P ∘ φ)).IsClosed ({𝟙 _} ∪ (focusOf (P ∘ φ)).accepted) ∧
        ¬ (focusOf (P ∘ φ)).IsTestClosed ({𝟙 _} ∪ (focusOf (P ∘ φ)).accepted)) ∧
      ¬ (IsInterval (focusOf (P ∘ φ))).ι.IsRightAdjoint ∧
      ¬ (IsInterval (focusOf (P ∘ φ))).ι.IsLeftAdjoint :=
    fun P hP0 hP => ⟨not_isClosed_union_focusOf φ P hP0 hP, no_adjoint_focusOf φ P hP0 hP⟩
  rintro P (rfl | rfl | rfl | rfl)
  exacts [key _ h0.1 (Weights.absorbed_eFocus e), key _ h0.2.1 (Weights.absorbed_oneFocus e),
    key _ h0.2.2.1 (Weights.absorbed_plusFocus hne), key _ h0.2.2.2 (Weights.absorbed_powFocus e)]

end Weighted

end Prog

end Contraction.Logic
