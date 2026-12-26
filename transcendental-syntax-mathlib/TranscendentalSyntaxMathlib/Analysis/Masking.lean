import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Masking over derivation systems

Paper I (Structure) at main 53df42cb, Section 6: Definition 6.16 (*Derivation systems*, STR-116),
Lemma 6.17 (*Rerouting*, STR-117) and Theorem 6.18 (*Masking over derivation systems*, STR-118),
with the proofs of Appendix *context:app-masking*, except (C) in the proof of Theorem 6.18(2),
which substitutes along the whole chain and repairs once (`exists_weight_pos_of_sources`). The
module uses no declaration of the package or of the core.

A derivation system (`DerivationSystem`) has patterns with a strict order `lt`, `lt q p` being
`q ⊲ p`, and for each pattern `p` a type `Der p` of the derivations of `p`. A derivation `d` of
`p` has a finite nonempty multiset `src d` of sources, each below `p`, and a coefficient `coef d`
in `(0, ∞)`. For each source `q` of `d` and each derivation `e` of `q`, the substitution
`subst d hq e`, the paper's `d ∘_q e`, is a derivation of `p` with the sources
`src(d) - q + src(e)`: the field `src_subst` says so with `q` added to both sides, which needs no
decidable equality of patterns, and `src_subst_eq` gives the paper's form. As a derivation, the
substitution has a coefficient in `(0, ∞)` too. For a function `u` from the patterns to `[0, ∞]`,
`weight u d` is `w_u(d) = c(d) ∏_{q ∈ src(d)} u(q)`, the product running over the multiset, and
`transform u` is `û(p) = u(p) + ∑_{d ∈ Der(p)} w_u(d)`. `LocallyFinite`, `Masked`, `normalForm`
(`N(u)`) and `DeletesValues` (`w ≼ v`) are the paper's notions.

* Lemma 6.17: (1) is `rerouting`; (2) is `observable_normalForm`, for monomials given by their
  multisets of patterns `pat` and their coefficients `c` in `(0, ∞]` (`ClosedUnderSubstitution`,
  `observable`).
* Theorem 6.18 is `masking`: (1) is `locallyFinite_normalForm`, `masked_normalForm_iff` and
  `transform_normalForm`; (2) is `transform_eq_iff`; (3) is `deletesValues_normalForm`, with
  `isLeast_normalForm` for its last sentence.

The order need not be well founded, and no proof uses induction along it. Repeated substitution
never repeats a multiset of sources (`ne_of_chain`): the largest pattern removed is never put
back. So rerouting stops, by local finiteness. For (2), a chain of patterns at which `N(u)` and
`N(v)` differ gives infinitely many derivations of its first pattern that are positive on one
side (`finite_side`), against local finiteness.
-/

namespace Contraction

open scoped ENNReal

universe u₁ u₂ u₃

/-- Definition 6.16 (*Derivation systems*) of Paper I. The patterns form the type `Pattern`, with
the strict order `lt` (`lt q p` is `q ⊲ p`), and `Der p` is the type of the derivations of `p`.
A derivation has a finite nonempty multiset of sources, each below its pattern, and a coefficient
in `(0, ∞)`. The substitution `subst d hq e` of a derivation `e` of a source `q` of `d` in `d` is
a derivation of the pattern of `d` with the sources `src(d) - q + src(e)`, stated in `src_subst`
with `q` added to both sides. The fields on the coefficients hold for every derivation, so for
the substitutions too. -/
structure DerivationSystem (Pattern : Type u₁) where
  /-- The strict order of the patterns: `lt q p` is `q ⊲ p`. -/
  lt : Pattern → Pattern → Prop
  /-- The order is irreflexive. -/
  lt_irrefl : ∀ p, ¬ lt p p
  /-- The order is transitive. -/
  lt_trans : ∀ {p q r}, lt p q → lt q r → lt p r
  /-- The derivations of a pattern. -/
  Der : Pattern → Type u₂
  /-- The sources of a derivation, a finite multiset of patterns. -/
  src : ∀ {p}, Der p → Multiset Pattern
  /-- The sources of a derivation are nonempty, as Definition 6.16 asks; no proof here uses
  this field. -/
  src_ne_zero : ∀ {p} (d : Der p), src d ≠ 0
  /-- Each source of a derivation of `p` is below `p`. -/
  lt_of_mem_src : ∀ {p} (d : Der p) {q}, q ∈ src d → lt q p
  /-- The coefficient of a derivation. -/
  coef : ∀ {p}, Der p → ℝ≥0∞
  /-- The coefficient of a derivation is positive. -/
  coef_pos : ∀ {p} (d : Der p), 0 < coef d
  /-- The coefficient of a derivation is finite. -/
  coef_lt_top : ∀ {p} (d : Der p), coef d < ∞
  /-- The substitution `d ∘_q e` of a derivation `e` of a source `q` of `d` in `d`. -/
  subst : ∀ {p} (d : Der p) {q}, q ∈ src d → Der q → Der p
  /-- The sources of `d ∘_q e` are `src(d) - q + src(e)`: with `q`, those of `d` and `e`. -/
  src_subst : ∀ {p} (d : Der p) {q} (hq : q ∈ src d) (e : Der q),
    q ::ₘ src (subst d hq e) = src d + src e

namespace DerivationSystem

/-! ## Multisets and finite products in `[0, ∞]` -/

section Products

variable {α : Type*} {m : Multiset α} {u v : α → ℝ≥0∞}

/-- If `a ∈ s` and `a ::ₘ t = s + n`, then `t = s.erase a + n`. -/
theorem eq_erase_add_of_cons_eq [DecidableEq α] {a : α} {s t n : Multiset α} (ha : a ∈ s)
    (h : a ::ₘ t = s + n) : t = s.erase a + n := by
  rw [← Multiset.cons_erase ha, Multiset.cons_add] at h
  exact (Multiset.cons_inj_right a).mp h

/-- A finite product in `[0, ∞]` is positive exactly when no factor is `0`. -/
theorem prod_map_ne_zero_iff : (m.map u).prod ≠ 0 ↔ ∀ q ∈ m, u q ≠ 0 := by
  simp only [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map, not_exists, not_and]

/-- A finite product in `[0, ∞]` is `∞` exactly when no factor is `0` and some factor is `∞`. -/
theorem prod_map_eq_top_iff :
    (m.map u).prod = ∞ ↔ (∀ q ∈ m, u q ≠ 0) ∧ ∃ q ∈ m, u q = ∞ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ENNReal.mul_eq_top, ih, prod_map_ne_zero_iff]
    simp only [Multiset.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    constructor
    · rintro (⟨ha, hm, hq⟩ | ⟨ha, hm⟩)
      · exact ⟨⟨ha, hm⟩, Or.inr hq⟩
      · exact ⟨⟨by simp [ha], hm⟩, Or.inl ha⟩
    · rintro ⟨⟨ha, hm⟩, ha' | hq⟩
      · exact Or.inr ⟨ha', hm⟩
      · exact Or.inl ⟨ha, hm, hq⟩

/-- A finite product in `[0, ∞]` is monotone in its factors: Mathlib's
`Multiset.prod_map_le_prod_map`. -/
theorem prod_map_mono (h : ∀ q ∈ m, u q ≤ v q) : (m.map u).prod ≤ (m.map v).prod :=
  Multiset.prod_map_le_prod_map u v h

/-- Two finite products agree when their factors agree on the multiset. -/
theorem prod_map_congr (h : ∀ q ∈ m, u q = v q) : (m.map u).prod = (m.map v).prod := by
  rw [Multiset.map_congr rfl h]

end Products

/-! ## Weights, transforms, masked patterns and normal forms -/

variable {Pattern : Type u₁} (S : DerivationSystem.{u₁, u₂} Pattern)

/-- The weight `w_u(d) = c(d) ∏_{q ∈ src(d)} u(q)` of a derivation, the product running over the
multiset of its sources. -/
noncomputable def weight (u : Pattern → ℝ≥0∞) {p : Pattern} (d : S.Der p) : ℝ≥0∞ :=
  S.coef d * ((S.src d).map u).prod

/-- The transform `û(p) = u(p) + ∑_{d ∈ Der(p)} w_u(d)`. -/
noncomputable def transform (u : Pattern → ℝ≥0∞) (p : Pattern) : ℝ≥0∞ :=
  u p + ∑' d : S.Der p, S.weight u d

/-- `u` is locally finite: for each pattern `p`, only finitely many derivations of `p` have a
positive weight. -/
def LocallyFinite (u : Pattern → ℝ≥0∞) : Prop :=
  ∀ p, {d : S.Der p | 0 < S.weight u d}.Finite

/-- The pattern `p` is masked in `u`: some derivation of `p` has the weight `∞`. -/
def Masked (u : Pattern → ℝ≥0∞) (p : Pattern) : Prop :=
  ∃ d : S.Der p, S.weight u d = ∞

open Classical in
/-- The normal form `N(u)`: `u` with every masked pattern set to `0`. -/
noncomputable def normalForm (u : Pattern → ℝ≥0∞) (p : Pattern) : ℝ≥0∞ :=
  if S.Masked u p then 0 else u p

/-- `w ≼ v`: `w(p) ∈ {0, v(p)}` for every `p`, so that `w` is `v` with some values deleted. -/
def DeletesValues {α : Type*} (w v : α → ℝ≥0∞) : Prop :=
  ∀ p, w p = 0 ∨ w p = v p

/-- `w ≼ v` implies `w ≤ v`, pointwise. -/
theorem DeletesValues.le {α : Type*} {w v : α → ℝ≥0∞} (h : DeletesValues w v) : w ≤ v := by
  intro p
  rcases h p with h0 | h1
  · rw [h0]
    exact zero_le
  · exact h1.le

variable {S} {u v x y : Pattern → ℝ≥0∞} {p : Pattern}

/-- The paper's form of the sources of a substitution, `src(d ∘_q e) = src(d) - q + src(e)`,
under decidable equality of patterns. -/
theorem src_subst_eq [DecidableEq Pattern] {d : S.Der p} {q : Pattern} (hq : q ∈ S.src d)
    (e : S.Der q) : S.src (S.subst d hq e) = (S.src d).erase q + S.src e :=
  eq_erase_add_of_cons_eq hq (S.src_subst d hq e)

/-- A source of `d ∘_q e` is a source of `d` or of `e`. -/
theorem mem_or_mem_of_mem_src_subst {d : S.Der p} {q : Pattern} (hq : q ∈ S.src d)
    (e : S.Der q) {r : Pattern} (hr : r ∈ S.src (S.subst d hq e)) :
    r ∈ S.src d ∨ r ∈ S.src e := by
  rw [← Multiset.mem_add, ← S.src_subst d hq e]
  exact Multiset.mem_cons_of_mem hr

/-- Each source of `e` is a source of `d ∘_q e`. -/
theorem mem_src_subst_of_mem_right {d : S.Der p} {q : Pattern} (hq : q ∈ S.src d)
    {e : S.Der q} {r : Pattern} (hr : r ∈ S.src e) : r ∈ S.src (S.subst d hq e) := by
  classical
  rw [src_subst_eq hq e]
  exact Multiset.mem_add.mpr (Or.inr hr)

/-- Each source of `d` other than `q` is a source of `d ∘_q e`. -/
theorem mem_src_subst_of_mem_of_ne {d : S.Der p} {q : Pattern} (hq : q ∈ S.src d)
    (e : S.Der q) {r : Pattern} (hr : r ∈ S.src d) (hrq : r ≠ q) :
    r ∈ S.src (S.subst d hq e) := by
  classical
  rw [src_subst_eq hq e]
  exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne hrq).mpr hr))

/-- The weight of a derivation is nonzero exactly when `u` is nonzero at each of its
sources. -/
theorem weight_ne_zero_iff {d : S.Der p} : S.weight u d ≠ 0 ↔ ∀ q ∈ S.src d, u q ≠ 0 := by
  rw [weight, mul_ne_zero_iff, prod_map_ne_zero_iff]
  exact and_iff_right (S.coef_pos d).ne'

/-- A derivation `d` is `u`-positive exactly when `u` is positive at each of its sources. -/
theorem weight_pos_iff {d : S.Der p} : 0 < S.weight u d ↔ ∀ q ∈ S.src d, u q ≠ 0 := by
  rw [pos_iff_ne_zero, weight_ne_zero_iff]

/-- A derivation has the weight `∞` exactly when `u` is positive at each of its sources and `∞`
at one of them. -/
theorem weight_eq_top_iff {d : S.Der p} :
    S.weight u d = ∞ ↔ (∀ q ∈ S.src d, u q ≠ 0) ∧ ∃ q ∈ S.src d, u q = ∞ := by
  rw [weight, ENNReal.mul_eq_top, ← prod_map_eq_top_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (S.coef_lt_top d).ne
  · exact fun h => Or.inl ⟨(S.coef_pos d).ne', h⟩

/-- The weight of a derivation is monotone in `u`. -/
theorem weight_mono {d : S.Der p} (h : u ≤ x) : S.weight u d ≤ S.weight x d :=
  mul_le_mul_right (prod_map_mono fun q _ => h q) _

/-- The weight of a derivation depends only on the values of `u` at its sources. -/
theorem weight_congr {d : S.Der p} (h : ∀ q ∈ S.src d, u q = x q) :
    S.weight u d = S.weight x d := by
  rw [weight, weight, prod_map_congr h]

/-- Substituting a derivation of weight `∞` in a derivation of weight `∞` gives a
derivation of weight `∞`. -/
theorem weight_subst_eq_top {d : S.Der p} {q : Pattern} (hq : q ∈ S.src d) {e : S.Der q}
    (hd : S.weight u d = ∞) (he : S.weight u e = ∞) : S.weight u (S.subst d hq e) = ∞ := by
  rw [weight_eq_top_iff] at hd he ⊢
  obtain ⟨r, hr, hrt⟩ := he.2
  refine ⟨fun s hs => ?_, r, mem_src_subst_of_mem_right hq hr, hrt⟩
  rcases mem_or_mem_of_mem_src_subst hq e hs with h | h
  exacts [hd.1 s h, he.1 s h]

/-- `N(u)` vanishes at the patterns masked in `u`. -/
theorem normalForm_of_masked (h : S.Masked u p) : S.normalForm u p = 0 := by
  simp [normalForm, h]

/-- `N(u)` agrees with `u` at the patterns not masked in `u`. -/
theorem normalForm_of_not_masked (h : ¬ S.Masked u p) : S.normalForm u p = u p := by
  simp [normalForm, h]

/-- `N(u) ≤ u`, pointwise. -/
theorem normalForm_le : S.normalForm u ≤ u := by
  intro p
  by_cases h : S.Masked u p
  · rw [normalForm_of_masked h]
    exact zero_le
  · rw [normalForm_of_not_masked h]

/-- A function below a locally finite function is locally finite. -/
theorem locallyFinite_of_le (hx : S.LocallyFinite x) (h : u ≤ x) : S.LocallyFinite u :=
  fun p => (hx p).subset fun _ hd => lt_of_lt_of_le hd (weight_mono h)

/-! ## Repeated substitution -/

variable (S) in
/-- In a finite nonempty set of patterns, some pattern has none of the set above it. -/
theorem exists_maximal (Q : Finset Pattern) (hQ : Q.Nonempty) :
    ∃ t ∈ Q, ∀ s ∈ Q, ¬ S.lt t s := by
  let r : Q → Q → Prop := fun a b => S.lt b.1 a.1
  have : IsTrans Q r := ⟨fun _ _ _ hab hbc => S.lt_trans hbc hab⟩
  have : Std.Irrefl r := ⟨fun a => S.lt_irrefl a.1⟩
  obtain ⟨t, -, ht⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨hQ.choose, hQ.choose_spec⟩, Set.mem_univ _⟩
  exact ⟨t.1, t.2, fun s hs hts => ht ⟨s, hs⟩ (Set.mem_univ _) hts⟩

variable (S) in
/-- *Repeated substitution* (Appendix *context:app-masking*): along a chain of multisets, each
obtained from the last by removing one copy of a pattern `q` and adding patterns below `q`, the
multisets are pairwise distinct. The multiplicity of the largest pattern removed between `i` and
`j` decreases strictly. -/
theorem ne_of_chain (m : ℕ → Multiset Pattern)
    (hm : ∀ l, ∃ q : Pattern, ∃ n : Multiset Pattern, (∀ s ∈ n, S.lt s q) ∧
      q ::ₘ m (l + 1) = m l + n)
    {i j : ℕ} (hij : i < j) : m i ≠ m j := by
  classical
  choose q n hn hmn using hm
  obtain ⟨t, htQ, htmax⟩ := S.exists_maximal ((Finset.Ico i j).image q)
    ⟨q i, Finset.mem_image_of_mem q (Finset.mem_Ico.mpr ⟨le_rfl, hij⟩)⟩
  have hnt : ∀ l, i ≤ l → l < j → (n l).count t = 0 := fun l hil hlj =>
    Multiset.count_eq_zero.mpr fun ht =>
      htmax (q l) (Finset.mem_image_of_mem q (Finset.mem_Ico.mpr ⟨hil, hlj⟩)) (hn l t ht)
  have hle : ∀ l, i ≤ l → l < j → (m (l + 1)).count t ≤ (m l).count t := by
    intro l hil hlj
    have h := congrArg (Multiset.count t) (hmn l)
    rw [Multiset.count_add, hnt l hil hlj, add_zero] at h
    by_cases hqt : q l = t
    · rw [hqt, Multiset.count_cons_self] at h
      omega
    · rw [Multiset.count_cons_of_ne (Ne.symm hqt)] at h
      omega
  have hmono : ∀ a b, i ≤ a → a ≤ b → b ≤ j → (m b).count t ≤ (m a).count t := by
    intro a b hia hab hbj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hle (a + k) (by omega) (by omega)).trans (ih (by omega))
  obtain ⟨l, hl, hlt⟩ := Finset.mem_image.mp htQ
  rw [Finset.mem_Ico] at hl
  have hdrop : (m (l + 1)).count t < (m l).count t := by
    have h := congrArg (Multiset.count t) (hmn l)
    rw [Multiset.count_add, hnt l hl.1 hl.2, add_zero, hlt, Multiset.count_cons_self] at h
    omega
  intro heq
  have h1 := hmono (l + 1) j (by omega) (by omega) le_rfl
  have h2 := hmono i l le_rfl hl.1 hl.2.le
  rw [heq] at h2
  omega

/-! ## Lemma 6.17 (*Rerouting*) -/

/-- Lemma 6.17(1) (*Rerouting*) of Paper I: if `u` is locally finite, every pattern masked in `u`
has a derivation of weight `∞` none of whose sources is masked in `u`. -/
theorem rerouting (hu : S.LocallyFinite u) (hp : S.Masked u p) :
    ∃ d : S.Der p, S.weight u d = ∞ ∧ ∀ q ∈ S.src d, ¬ S.Masked u q := by
  by_contra hcon
  push Not at hcon
  have step : ∀ d : {d : S.Der p // S.weight u d = ∞},
      ∃ d' : {d : S.Der p // S.weight u d = ∞}, ∃ q : Pattern, ∃ n : Multiset Pattern,
        (∀ s ∈ n, S.lt s q) ∧ q ::ₘ S.src d'.1 = S.src d.1 + n := by
    rintro ⟨d, hd⟩
    obtain ⟨q, hq, e, he⟩ := hcon d hd
    exact ⟨⟨S.subst d hq e, weight_subst_eq_top hq hd he⟩, q, S.src e,
      fun s hs => S.lt_of_mem_src e hs, S.src_subst d hq e⟩
  choose next hnext using step
  obtain ⟨d₀, hd₀⟩ := hp
  let seq : ℕ → {d : S.Der p // S.weight u d = ∞} := fun l =>
    Nat.rec (motive := fun _ => {d : S.Der p // S.weight u d = ∞}) ⟨d₀, hd₀⟩
      (fun _ d => next d) l
  have hne : ∀ i j, i < j → S.src (seq i).1 ≠ S.src (seq j).1 := fun i j hij =>
    S.ne_of_chain (fun l => S.src (seq l).1) (fun l => hnext (seq l)) hij
  have hinj : Function.Injective fun l => (seq l).1 := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (congrArg S.src hij) (hne i j h)
    · exact h
    · exact absurd (congrArg S.src hij).symm (hne j i h)
  refine Set.infinite_range_of_injective hinj ((hu p).subset ?_)
  rintro _ ⟨l, rfl⟩
  change 0 < S.weight u (seq l).1
  rw [(seq l).2]
  exact ENNReal.zero_lt_top

variable (S) in
/-- The monomials of an observable, given by their multisets of patterns, are closed under
substitution: for each monomial `α`, each pattern `q` of `α` and each derivation `e` of `q`, some
monomial `β` has the patterns `src(α) - q + src(e)`, that is, with `q`, those of `α` and `e`. -/
def ClosedUnderSubstitution {A : Type u₃} (pat : A → Multiset Pattern) : Prop :=
  ∀ α q, q ∈ pat α → ∀ e : S.Der q, ∃ β, q ::ₘ pat β = pat α + S.src e

/-- The observable `Φ(u) = ∑_{α ∈ 𝒜} c(α) ∏_{q ∈ src(α)} u(q)` of the monomials `α : A`, with
the multisets of patterns `pat α` and the coefficients `c α`. -/
noncomputable def observable {A : Type u₃} (pat : A → Multiset Pattern) (c : A → ℝ≥0∞)
    (u : Pattern → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' α, c α * ((pat α).map u).prod

/-- An observable is monotone in `u`. -/
theorem observable_mono {A : Type u₃} (pat : A → Multiset Pattern) (c : A → ℝ≥0∞)
    (h : u ≤ x) : observable pat c u ≤ observable pat c x :=
  tsum_le_tsum fun _ => mul_le_mul_right (prod_map_mono fun q _ => h q) _

open Classical in
/-- Replacing, one at a time, each copy of a masked pattern of a monomial by the sources of a
derivation given by rerouting gives a monomial whose patterns are unmasked, with positive values
of `u`, one of them `∞`. -/
theorem exists_unmasked_top (hu : S.LocallyFinite u) {A : Type u₃} {pat : A → Multiset Pattern}
    (hA : S.ClosedUnderSubstitution pat) :
    ∀ (k : ℕ) (α : A), (pat α).countP (S.Masked u) = k → (∀ q ∈ pat α, u q ≠ 0) →
      (∃ q ∈ pat α, S.Masked u q ∨ u q = ∞) →
      ∃ β, (∀ q ∈ pat β, ¬ S.Masked u q ∧ u q ≠ 0) ∧ ∃ q ∈ pat β, u q = ∞ := by
  intro k
  induction k with
  | zero =>
    intro α hk h0 htop
    have hnm : ∀ q ∈ pat α, ¬ S.Masked u q := Multiset.countP_eq_zero.mp hk
    obtain ⟨q, hq, hq'⟩ := htop
    exact ⟨α, fun q hq => ⟨hnm q hq, h0 q hq⟩, q, hq, hq'.resolve_left (hnm q hq)⟩
  | succ k ih =>
    intro α hk h0 _
    obtain ⟨q, hq, hqm⟩ := Multiset.countP_pos.mp (by omega : 0 < (pat α).countP (S.Masked u))
    obtain ⟨e, he, hes⟩ := rerouting hu hqm
    obtain ⟨β, hβ⟩ := hA α q hq e
    have hβ' := eq_erase_add_of_cons_eq hq hβ
    rw [weight_eq_top_iff] at he
    obtain ⟨he0, r, hr, hrt⟩ := he
    have hcount : (pat β).countP (S.Masked u) = k := by
      have h1 := Multiset.countP_cons_of_pos (p := S.Masked u) ((pat α).erase q) hqm
      rw [Multiset.cons_erase hq] at h1
      rw [hβ', Multiset.countP_add, Multiset.countP_eq_zero.mpr hes, add_zero]
      omega
    have hpos : ∀ s ∈ pat β, u s ≠ 0 := by
      intro s hs
      rw [hβ', Multiset.mem_add] at hs
      rcases hs with hs | hs
      exacts [h0 s (Multiset.mem_of_mem_erase hs), he0 s hs]
    exact ih β hcount hpos ⟨r, hβ' ▸ Multiset.mem_add.mpr (Or.inr hr), Or.inr hrt⟩

/-- Lemma 6.17(2) of Paper I: if `u` is locally finite, every observable of monomials with
coefficients in `(0, ∞]`, closed under substitution, has `Φ(N(u)) = Φ(u)`. -/
theorem observable_normalForm (hu : S.LocallyFinite u) {A : Type u₃}
    (pat : A → Multiset Pattern) (c : A → ℝ≥0∞) (hc : ∀ α, 0 < c α)
    (hA : S.ClosedUnderSubstitution pat) :
    observable pat c (S.normalForm u) = observable pat c u := by
  classical
  by_cases h : ∃ α, c α * ((pat α).map u).prod ≠ 0 ∧ ∃ q ∈ pat α, S.Masked u q
  · obtain ⟨α, hα, q, hq, hqm⟩ := h
    have h0 : ∀ q ∈ pat α, u q ≠ 0 := prod_map_ne_zero_iff.mp (right_ne_zero_of_mul hα)
    obtain ⟨β, hβ, r, hr, hrt⟩ := exists_unmasked_top hu hA _ α rfl h0 ⟨q, hq, Or.inl hqm⟩
    have hterm : c β * ((pat β).map (S.normalForm u)).prod = ∞ := by
      rw [prod_map_congr fun q hq => normalForm_of_not_masked (hβ q hq).1, ENNReal.mul_eq_top]
      exact Or.inl ⟨(hc β).ne', prod_map_eq_top_iff.mpr ⟨fun q hq => (hβ q hq).2, r, hr, hrt⟩⟩
    have hN : observable pat c (S.normalForm u) = ∞ := by
      refine top_unique ?_
      rw [← hterm]
      exact le_tsum (fun α => c α * ((pat α).map (S.normalForm u)).prod) β
    rw [hN, eq_comm, ← top_le_iff, ← hN]
    exact observable_mono pat c normalForm_le
  · push Not at h
    refine tsum_congr fun α => ?_
    by_cases hα : c α * ((pat α).map u).prod = 0
    · rw [hα]
      exact nonpos_iff_eq_zero.mp
        (le_of_le_of_eq (mul_le_mul_right (prod_map_mono fun q _ => normalForm_le q) _) hα)
    · rw [prod_map_congr fun q hq => normalForm_of_not_masked (h α hα q hq)]

/-! ## Theorem 6.18 (1) -/

/-- Theorem 6.18(1) of Paper I: `N(u)` is locally finite. -/
theorem locallyFinite_normalForm (hu : S.LocallyFinite u) : S.LocallyFinite (S.normalForm u) :=
  locallyFinite_of_le hu normalForm_le

/-- Theorem 6.18(1) of Paper I: `N(u)` has the masked patterns of `u`. -/
theorem masked_normalForm_iff (hu : S.LocallyFinite u) :
    S.Masked (S.normalForm u) p ↔ S.Masked u p := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, top_unique ?_⟩
    rw [← hd]
    exact weight_mono normalForm_le
  · intro hp
    obtain ⟨d, hd, hns⟩ := rerouting hu hp
    exact ⟨d, (weight_congr fun q hq => normalForm_of_not_masked (hns q hq)).trans hd⟩

/-- A sum in `[0, ∞]` over `Option β` is its term at `none` plus the sum over `β`. -/
theorem tsum_option_eq {β : Type*} (f : Option β → ℝ≥0∞) :
    ∑' o, f o = f none + ∑' b, f (some b) := by
  classical
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  rw [← (Option.some_injective β).tsum_eq]
  · simp
  · intro o ho
    cases o with
    | none => simp at ho
    | some b => exact ⟨b, rfl⟩

variable (S) in
/-- The monomials of the transform at `p`: each derivation of `p`, with its sources, and `none`,
with the single pattern `p`. -/
def transformPatterns (p : Pattern) : Option (S.Der p) → Multiset Pattern
  | none => {p}
  | some d => S.src d

variable (S) in
/-- The coefficients of the monomials of the transform at `p`: `1` at `none`. -/
noncomputable def transformCoefficients (p : Pattern) : Option (S.Der p) → ℝ≥0∞
  | none => 1
  | some d => S.coef d

variable (S) in
/-- The transform at `p` is the observable of the monomials `transformPatterns p`, with
the coefficients `transformCoefficients p`. -/
theorem transform_eq_observable (u : Pattern → ℝ≥0∞) (p : Pattern) :
    S.transform u p = observable (S.transformPatterns p) (S.transformCoefficients p) u := by
  rw [observable, tsum_option_eq]
  simp [transform, transformPatterns, transformCoefficients, weight]

variable (S) in
/-- The coefficients of the monomials of the transform are positive. -/
theorem transformCoefficients_pos (p : Pattern) (o : Option (S.Der p)) :
    0 < S.transformCoefficients p o := by
  cases o with
  | none => simp [transformCoefficients]
  | some d => exact S.coef_pos d

variable (S) in
/-- The monomials of the transform are closed under substitution: substituting a derivation `e`
of `p` in the monomial `none` gives `e`. -/
theorem closedUnderSubstitution_transformPatterns (p : Pattern) :
    S.ClosedUnderSubstitution (S.transformPatterns p) := by
  rintro (_ | d) q hq e
  · simp only [transformPatterns, Multiset.mem_singleton] at hq
    subst hq
    exact ⟨some e, (Multiset.singleton_add q (S.src e)).symm⟩
  · exact ⟨some (S.subst d hq e), S.src_subst d hq e⟩

/-- Theorem 6.18(1) of Paper I: `N(u)` has the transform of `u`. -/
theorem transform_normalForm (hu : S.LocallyFinite u) :
    S.transform (S.normalForm u) = S.transform u := by
  funext p
  rw [transform_eq_observable, transform_eq_observable]
  exact observable_normalForm hu _ _ (S.transformCoefficients_pos p)
    (S.closedUnderSubstitution_transformPatterns p)

/-! ## Theorem 6.18 (2) -/

/-- If `x` is locally finite and `p` is not masked in `x`, the derivations of `p` have a
finite total weight. -/
theorem tsum_weight_ne_top (hx : S.LocallyFinite x) (hp : ¬ S.Masked x p) :
    ∑' d : S.Der p, S.weight x d ≠ ∞ := by
  classical
  have hsupp : ∀ d ∉ (hx p).toFinset, S.weight x d = 0 := by
    intro d hd
    have hd' : ¬ 0 < S.weight x d := fun h' => hd ((hx p).mem_toFinset.mpr h')
    exact nonpos_iff_eq_zero.mp (not_lt.mp hd')
  rw [tsum_eq_sum hsupp]
  exact ENNReal.sum_ne_top.mpr fun d _ hd => hp ⟨d, hd⟩

/-- (F1) in the proof of Theorem 6.18(2): if `x` and `y` vanish at their masked patterns and
have the same transform, each pattern at which they differ has a derivation that is positive on
one side and has a source at which they differ. -/
theorem exists_side (hx : S.LocallyFinite x) (hx0 : ∀ p, S.Masked x p → x p = 0)
    (hy0 : ∀ p, S.Masked y p → y p = 0) (h : S.transform x = S.transform y) (hp : x p ≠ y p) :
    ∃ d : S.Der p, (0 < S.weight x d ∨ 0 < S.weight y d) ∧ ∃ q ∈ S.src d, x q ≠ y q := by
  by_contra hcon
  push Not at hcon
  have hw : ∀ d : S.Der p, S.weight x d = S.weight y d := by
    intro d
    by_cases hd : 0 < S.weight x d ∨ 0 < S.weight y d
    · exact weight_congr (hcon d hd)
    · push Not at hd
      rw [nonpos_iff_eq_zero.mp hd.1, nonpos_iff_eq_zero.mp hd.2]
  by_cases hm : S.Masked x p
  · obtain ⟨d, hd⟩ := hm
    exact hp ((hx0 p ⟨d, hd⟩).trans (hy0 p ⟨d, (hw d).symm.trans hd⟩).symm)
  · have hp' := congrFun h p
    simp only [transform] at hp'
    rw [← tsum_congr hw] at hp'
    exact hp ((ENNReal.add_left_inj (tsum_weight_ne_top hx hm)).mp hp')

/-- (F2) in the proof of Theorem 6.18(2): if `x` and `y` have the same transform and differ at
`q`, with `x(q) = 0`, then `q` has an `x`-positive derivation. -/
theorem exists_weight_pos_of_eq_zero (h : S.transform x = S.transform y) {q : Pattern}
    (hq : x q ≠ y q) (hx : x q = 0) : ∃ e : S.Der q, 0 < S.weight x e := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑' e : S.Der q, S.weight x e = 0 :=
    tsum_eq_zero_iff.mpr fun e => nonpos_iff_eq_zero.mp (hcon e)
  have hq' := congrFun h q
  simp only [transform] at hq'
  rw [hx, hsum, add_zero] at hq'
  have hy : y q = 0 := by
    have hle : y q ≤ y q + ∑' e : S.Der q, S.weight y e := le_self_add
    rw [← hq'] at hle
    exact nonpos_iff_eq_zero.mp hle
  exact hq (hx.trans hy.symm)

open Classical in
/-- Substituting, at each copy of a source `q` of `d` with `x(q) = 0`, one at a time, an
`x`-positive derivation of `q` gives an `x`-positive derivation that keeps the sources of `d` at
which `x` is positive. -/
theorem exists_weight_pos_of_sources (x : Pattern → ℝ≥0∞) :
    ∀ (k : ℕ) {p : Pattern} (d : S.Der p), (S.src d).countP (fun q => x q = 0) = k →
      (∀ q ∈ S.src d, x q = 0 → ∃ e : S.Der q, 0 < S.weight x e) →
      ∃ d' : S.Der p, 0 < S.weight x d' ∧ ∀ q ∈ S.src d, x q ≠ 0 → q ∈ S.src d' := by
  intro k
  induction k with
  | zero =>
    intro p d hk _
    exact ⟨d, weight_pos_iff.mpr fun q hq => Multiset.countP_eq_zero.mp hk q hq,
      fun q hq _ => hq⟩
  | succ k ih =>
    intro p d hk H
    obtain ⟨q, hq, hq0⟩ :=
      Multiset.countP_pos.mp (by omega : 0 < (S.src d).countP fun q => x q = 0)
    obtain ⟨e, he⟩ := H q hq hq0
    have he' := weight_pos_iff.mp he
    have hcount : (S.src (S.subst d hq e)).countP (fun q => x q = 0) = k := by
      have h1 := Multiset.countP_cons_of_pos (p := fun q => x q = 0) ((S.src d).erase q) hq0
      rw [Multiset.cons_erase hq] at h1
      rw [src_subst_eq, Multiset.countP_add,
        Multiset.countP_eq_zero.mpr fun r hr => he' r hr, add_zero]
      omega
    have H' : ∀ r ∈ S.src (S.subst d hq e), x r = 0 → ∃ e' : S.Der r, 0 < S.weight x e' := by
      intro r hr hr0
      rcases mem_or_mem_of_mem_src_subst hq e hr with h | h
      · exact H r h hr0
      · exact absurd hr0 (he' r h)
    obtain ⟨d', hd', hkeep⟩ := ih (S.subst d hq e) hcount H'
    refine ⟨d', hd', fun r hr hr0 => hkeep r ?_ hr0⟩
    have hrq : r ≠ q := fun hrq => hr0 (by rw [hrq]; exact hq0)
    exact mem_src_subst_of_mem_of_ne hq e hr hrq

variable (S) in
/-- A sequence of patterns that descends strictly at each step is injective. -/
theorem injective_of_lt_succ (r : ℕ → Pattern) (h : ∀ k, S.lt (r (k + 1)) (r k)) :
    Function.Injective r := by
  have hlt : ∀ i k, S.lt (r (i + k + 1)) (r i) := by
    intro i k
    induction k with
    | zero => exact h i
    | succ k ih => exact S.lt_trans (h (i + k + 1)) ih
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h'
    exact S.lt_irrefl (r i) (hij ▸ hlt i k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h'
    exact S.lt_irrefl (r j) (hij ▸ hlt j k)

/-- The last step of the proof of Theorem 6.18(2): derivations of one pattern `p₀`, with sources
at which `x` or `y` is positive, and with the patterns `r k` among their sources, for an
injective `r`, give `x`-positive derivations of `p₀` with these sources, at each `k` with
`x(r k) > 0`. A locally finite `x` is so positive at only finitely many `r k`. -/
theorem finite_side (hx : S.LocallyFinite x) (h : S.transform x = S.transform y)
    {p₀ : Pattern} (r : ℕ → Pattern) (hr : Function.Injective r)
    (hE : ∀ k, ∃ e : S.Der p₀, (∀ q ∈ S.src e, x q ≠ 0 ∨ y q ≠ 0) ∧ r k ∈ S.src e) :
    {k | x (r k) ≠ 0}.Finite := by
  classical
  have hg : ∀ k, x (r k) ≠ 0 → ∃ g : S.Der p₀, 0 < S.weight x g ∧ r k ∈ S.src g := by
    intro k hk
    obtain ⟨e, he, hmem⟩ := hE k
    have hrep : ∀ q ∈ S.src e, x q = 0 → ∃ e' : S.Der q, 0 < S.weight x e' := by
      intro q hq hq0
      refine exists_weight_pos_of_eq_zero h (fun hxy => ?_) hq0
      rcases he q hq with h1 | h1
      · exact h1 hq0
      · exact h1 (hxy.symm.trans hq0)
    obtain ⟨g, hgx, hkeep⟩ := exists_weight_pos_of_sources x _ e rfl hrep
    exact ⟨g, hgx, hkeep _ hmem hk⟩
  have hT : (⋃ g ∈ {g : S.Der p₀ | 0 < S.weight x g}, {q | q ∈ S.src g}).Finite :=
    (hx p₀).biUnion fun g _ => Multiset.finite_toSet (S.src g)
  refine Set.Finite.of_finite_image (hT.subset ?_) hr.injOn
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨g, hgx, hmem⟩ := hg k hk
  exact Set.mem_biUnion hgx hmem

/-- The core of Theorem 6.18(2) of Paper I: two locally finite functions that vanish at their
masked patterns and have the same transform are equal. -/
theorem eq_of_transform_eq (hx : S.LocallyFinite x) (hy : S.LocallyFinite y)
    (hx0 : ∀ p, S.Masked x p → x p = 0) (hy0 : ∀ p, S.Masked y p → y p = 0)
    (h : S.transform x = S.transform y) : x = y := by
  by_contra hne
  obtain ⟨p₀, hp₀⟩ : ∃ p, x p ≠ y p := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have F1 := fun p (hp : x p ≠ y p) => exists_side hx hx0 hy0 h hp
  choose dd hdd qq hqq hqD using F1
  let next : {p // x p ≠ y p} → {p // x p ≠ y p} := fun c => ⟨qq c.1 c.2, hqD c.1 c.2⟩
  let r : ℕ → {p // x p ≠ y p} := fun k =>
    Nat.rec (motive := fun _ => {p // x p ≠ y p}) ⟨p₀, hp₀⟩ (fun _ c => next c) k
  have hside : ∀ c : {p // x p ≠ y p}, ∀ q ∈ S.src (dd c.1 c.2), x q ≠ 0 ∨ y q ≠ 0 := by
    intro c q hq
    rcases hdd c.1 c.2 with h' | h'
    · exact Or.inl (weight_pos_iff.mp h' q hq)
    · exact Or.inr (weight_pos_iff.mp h' q hq)
  -- Substituting along the chain: a derivation of `r i` through `r (i + m + 1)`.
  have hchain : ∀ m i, ∃ e : S.Der (r i).1, (∀ q ∈ S.src e, x q ≠ 0 ∨ y q ≠ 0) ∧
      (r (i + m + 1)).1 ∈ S.src e := by
    intro m
    induction m with
    | zero => exact fun i => ⟨dd (r i).1 (r i).2, hside (r i), hqq (r i).1 (r i).2⟩
    | succ m ih =>
      intro i
      obtain ⟨e, he, hmem⟩ := ih (i + 1)
      refine ⟨S.subst (dd (r i).1 (r i).2) (hqq (r i).1 (r i).2) e, fun q hq => ?_, ?_⟩
      · rcases mem_or_mem_of_mem_src_subst _ e hq with h' | h'
        exacts [hside (r i) q h', he q h']
      · rw [show i + (m + 1) + 1 = i + 1 + m + 1 by omega]
        exact mem_src_subst_of_mem_right _ hmem
  have hlt : ∀ k, S.lt (r (k + 1)).1 (r k).1 := fun k =>
    S.lt_of_mem_src _ (hqq (r k).1 (r k).2)
  have hinj : Function.Injective fun k => (r (k + 1)).1 := fun a b hab =>
    Nat.succ_injective (S.injective_of_lt_succ (fun k => (r k).1) hlt hab)
  have hE : ∀ k, ∃ e : S.Der (r 0).1, (∀ q ∈ S.src e, x q ≠ 0 ∨ y q ≠ 0) ∧
      (r (k + 1)).1 ∈ S.src e := by
    intro k
    obtain ⟨e, he, hmem⟩ := hchain k 0
    exact ⟨e, he, by rwa [Nat.zero_add] at hmem⟩
  have hfx := finite_side hx h (fun k => (r (k + 1)).1) hinj hE
  have hfy := finite_side hy h.symm (fun k => (r (k + 1)).1) hinj fun k => by
    obtain ⟨e, he, hmem⟩ := hE k
    exact ⟨e, fun q hq => (he q hq).symm, hmem⟩
  have hcover : {k | x (r (k + 1)).1 ≠ 0} ∪ {k | y (r (k + 1)).1 ≠ 0} = Set.univ := by
    refine Set.eq_univ_of_forall fun k => ?_
    by_cases hk : x (r (k + 1)).1 = 0
    · exact Or.inr fun hy => (r (k + 1)).2 (hk.trans hy.symm)
    · exact Or.inl hk
  have hfin := hfx.union hfy
  rw [hcover] at hfin
  exact Set.infinite_univ hfin

/-- Theorem 6.18(2) of Paper I: for locally finite `u` and `v`, `û = v̂` if and only if
`N(u) = N(v)`. -/
theorem transform_eq_iff (hu : S.LocallyFinite u) (hv : S.LocallyFinite v) :
    S.transform u = S.transform v ↔ S.normalForm u = S.normalForm v := by
  constructor
  · intro h
    refine eq_of_transform_eq (locallyFinite_normalForm hu) (locallyFinite_normalForm hv)
      (fun p hp => normalForm_of_masked ((masked_normalForm_iff hu).mp hp))
      (fun p hp => normalForm_of_masked ((masked_normalForm_iff hv).mp hp)) ?_
    rw [transform_normalForm hu, transform_normalForm hv, h]
  · intro h
    rw [← transform_normalForm hu, h, transform_normalForm hv]

/-! ## Theorem 6.18 (3) -/

/-- Theorem 6.18(3) of Paper I: for locally finite `u` and `v`, if `v̂ = û`, then `N(u) ≼ v`. -/
theorem deletesValues_normalForm (hu : S.LocallyFinite u) (hv : S.LocallyFinite v)
    (h : S.transform v = S.transform u) : DeletesValues (S.normalForm u) v := by
  rw [← (transform_eq_iff hv hu).mp h]
  intro p
  by_cases hp : S.Masked v p
  · exact Or.inl (normalForm_of_masked hp)
  · exact Or.inr (normalForm_of_not_masked hp)

/-- The last sentence of Theorem 6.18(3) of Paper I, pointwise: `N(u)` is the least locally
finite function with the transform `û`. For `≼` it is `deletesValues_normalForm`. -/
theorem isLeast_normalForm (hu : S.LocallyFinite u) :
    IsLeast {w | S.LocallyFinite w ∧ S.transform w = S.transform u} (S.normalForm u) :=
  ⟨⟨locallyFinite_normalForm hu, transform_normalForm hu⟩,
    fun _ hw => (deletesValues_normalForm hu hw.1 hw.2).le⟩

/-- Theorem 6.18 (*Masking over derivation systems*) of Paper I, for locally finite `u` and `v`:
(1) `N(u)` is locally finite, has the masked patterns of `u`, and has the transform `û`;
(2) `û = v̂` if and only if `N(u) = N(v)`; (3) if `v̂ = û`, then `N(u) ≼ v`, so `N(u)` is the
least locally finite function with the transform `û`, for `≼` and pointwise. -/
theorem masking (hu : S.LocallyFinite u) (hv : S.LocallyFinite v) :
    (S.LocallyFinite (S.normalForm u) ∧ (∀ p, S.Masked (S.normalForm u) p ↔ S.Masked u p) ∧
      S.transform (S.normalForm u) = S.transform u) ∧
    (S.transform u = S.transform v ↔ S.normalForm u = S.normalForm v) ∧
    ((S.transform v = S.transform u → DeletesValues (S.normalForm u) v) ∧
      S.normalForm u ∈ {w | S.LocallyFinite w ∧ S.transform w = S.transform u} ∧
      (∀ w, S.LocallyFinite w → S.transform w = S.transform u →
        DeletesValues (S.normalForm u) w) ∧
      IsLeast {w | S.LocallyFinite w ∧ S.transform w = S.transform u} (S.normalForm u)) :=
  ⟨⟨locallyFinite_normalForm hu, fun _ => masked_normalForm_iff hu, transform_normalForm hu⟩,
    transform_eq_iff hu hv,
    ⟨deletesValues_normalForm hu hv, ⟨locallyFinite_normalForm hu, transform_normalForm hu⟩,
      fun _ hw => deletesValues_normalForm hu hw, isLeast_normalForm hu⟩⟩

end DerivationSystem

end Contraction
