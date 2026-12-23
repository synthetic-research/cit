import Mathlib.Tactic.Abel
import TranscendentalSyntaxMathlib.ProofNets.MixCounts
import TranscendentalSyntaxMathlib.UniformPoints.Soundness
import TranscendentalSyntaxMathlib.UniformPoints.Traps

/-!
# Shapes, traps and readings

Paper III (Logic) at main c907da17, the abstract theorem behind Theorem 5.84 (LOG-194), "Theorem U
(shape, traps and readings)" of its targets, read in one set of symbols over any model of the rules
of `Execution.lean`, at any focus `q`. Fix a class `I` of interpretations by tight types with the
snake property (`Interpretation.Snake`, Paper III's tests of `α*` read as points of `α`) and a
formula `G` with distinct leaves. The hypotheses:

* **(H1)** a shift system `S` for the focus (`ShiftSystem`);
* **(H2) shapes** (`HasShapes`): every uniform point of `G` is `λ_π + r`, with `π` a linking and
  `r` in a set `M₀` of scalars (Lemma 5.83 (LOG-196) for Prog);
* **(H3) traps** (`HasTraps`): for every linking `π` that is not a mix net, some cycle data, some
  interpretation of the class and some trap for them satisfy (TC) and (CY): the trap test `x^G`
  meets `λ_π` in a scalar `c` with `c + r ∉ K_L` for every `r ∈ M₀`;
* **(H4) registers** (`HasRegisters`): sets `Γ_m` of scalars, with `0 ∈ Γ_0` and two distinct
  members of `Γ_m` for `m ≥ 1`, such that for the linking `λ` of a proof of `G` with `m` mix rules
  (`CountedProofLinking`), every accepted scalar `f` and every `g ∈ Γ_m`, some interpretation of
  the class has a test `x` of `G` with `x ∘ λ = f + g` (Lemma 5.81 (LOG-197) for Prog);
* **(H5)** the focus absorbs no scalar but `0`: `Stab(F) = {0}` (`Absorbs`, Definition 3.12
  (LOG-020)).

The conclusions:

1. (`linkSeries_add_mem_uniformPoints_iff`) Under (H4), for a proof net `π` and a scalar `r`,
   `λ_π + r` is uniform exactly when the focus absorbs `r`: by Lemma S0
   (`IsProofNet.linkSeries_mem_uniformPoints`) one way, by (H4) at `g = 0` the other.
2. (`exists_absorbs_ne_zero`) Under (H4), if `λ_π + r` is uniform for a mix net `π` that is not a
   proof net, the focus absorbs a scalar other than `0`: every proof of `π` uses the mix rule
   (`IsMixNet.pos_of_countedProofLinking`), so the focus absorbs every `g + r` with `g ∈ Γ_m`, and
   two distinct `g` cannot both be inverses of `r`.
3. (`exists_isMixNet_of_mem_uniformPoints`) Under (H1) to (H3), every uniform point is `λ_π + r`
   with `r ∈ M₀` and `π` a mix net: otherwise the trap test of (H3) is shiftable, by Lemma U2
   (`Trap.execute_mem_acceptedWith`), against (CY).
4. (`uniformPoints_eq`) Under (H1) to (H5), the uniform points of `G` are exactly the series of its
   proof nets.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `IsLinking`, `IsProofNet`, `IsMixNet`, `CycleData`,
`CountedProofLinking`, `IsProofNet.countedProofLinking`, `IsMixNet.exists_countedProofLinking`,
`IsMixNet.pos_of_countedProofLinking` (from `ProofNets/`); and the declarations of
`Execution.lean`, `Polars.lean`, `Formulas.lean`, `Shifts.lean`, `Soundness.lean` and `Traps.lean`.
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open OneSetExecution

universe u v w

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

/-! ## Absorbed scalars -/

/-- **An absorbed scalar** (Paper III at main c907da17, Definition 3.12 (LOG-020)): adding `c` to
an accepted scalar gives an accepted scalar, `Stab(F)(c)`. -/
def Absorbs (q : Ser → Prop) (c : Ser) : Prop :=
  ∀ σ, IsScalar σ → q σ → q (σ + c)

/-- The focus absorbs `0`. -/
theorem absorbs_zero (q : Ser → Prop) : Absorbs q (0 : Ser) :=
  fun σ _ h => by rwa [add_zero]

/-- A test meets `u + r`, for a scalar `r`, in its outcome against `u` plus `r`. -/
theorem execute_add_add_of_isScalar (R : Set Sym) {u r : Ser} (x : Ser) (hr : IsScalar r) :
    execute R (u + r + x) = execute R (u + x) + r := by
  rw [add_right_comm, execute_add_of_noLiteralOn' R _ (hr.noLiteralOn R)]

variable [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign}

/-- **An absorbed scalar moves points to points** (Paper III at main c907da17, the first half of
Proposition 5.4 (LOG-049), for tight types): if `u` is a point of `G` and the focus absorbs the
scalar `r`, then `u + r` is a point of `G`. -/
theorem add_mem_points_of_absorbs (T : Interpretation q s) {G : Formula Sym} {u r : Ser}
    (hu : u ∈ T.points G) (hr : IsScalar r) (habs : Absorbs q r) : u + r ∈ T.points G := by
  rw [T.points_eq_polarOn G] at hu ⊢
  refine ⟨hu.1.add (hr.liesOn _ _), fun x hx => ?_⟩
  rw [← add_assoc, execute_add_of_noLiteralOn' _ _ (hr.noLiteralOn _)]
  exact habs _ (isScalar_execute_add (T.liesOn_of_mem_tests hx) hu.1) (hu.2 x hx)

/-! ## The hypotheses -/

variable {Atom : Type w}

/-- **(H2) Shapes** (the shape hypothesis of Theorem U; Lemma 5.83 (LOG-196) for Prog): every
uniform point of `G` for the class `I` is the series of a linking plus a scalar of `M₀`. -/
def HasShapes (atom : Sym → Atom) (I : Set (Interpretation q s)) (G : Formula Sym)
    (M₀ : Set Ser) : Prop :=
  ∀ u ∈ uniformPoints I G, ∃ L r, IsLinking atom s G.leaves L ∧ r ∈ M₀ ∧ u = linkSeries L + r

/-- **(H3) Traps** (the trap hypothesis of Theorem U; the trap of the appendix proof of Lemma 5.83
(LOG-196) for Prog): for every linking of `G` that is not a mix net, some cycle data, some
interpretation of the class `I` and some trap for them satisfy (TC) and (CY): the trap test of `G`
meets the series of the linking in a scalar `c` with `c + r ∉ K_L` for every `r ∈ M₀`. -/
def HasTraps (atom : Sym → Atom) (S : ShiftSystem q) (I : Set (Interpretation q s))
    (G : Formula Sym) (M₀ : Set Ser) : Prop :=
  ∀ L, IsLinking atom s G.leaves L → ¬IsMixNet atom s G L →
    ∃ D : CycleData G L, ∃ T ∈ I, ∃ θ : Trap S T D, θ.MeetsSafePoints ∧
      ∀ r ∈ M₀, execute ↑G.leaves (linkSeries L + θ.test G) + r ∉ acceptedWith q S.tolerated

/-- **(H4) Registers** (the register hypothesis of Theorem U; Lemma 5.81 (LOG-197) for Prog): for
the linking `λ` of a proof of `G` with `m` mix rules, every accepted scalar `f` and every
`g ∈ Γ m`, some interpretation of the class `I` has a test `x` of `G` with `x ∘ λ = f + g`. -/
def HasRegisters (atom : Sym → Atom) (I : Set (Interpretation q s)) (G : Formula Sym)
    (Γ : ℕ → Set Ser) : Prop :=
  ∀ m L, CountedProofLinking atom s m [G] L → ∀ f, IsScalar f → q f → ∀ g ∈ Γ m,
    ∃ T ∈ I, ∃ x ∈ T.tests G, execute ↑G.leaves (linkSeries L + x) = f + g

/-! ## Theorem U -/

variable {atom : Sym → Atom}

/-- **Theorem U (1)** (the targets of Theorem 5.84 (LOG-194)): under (H4), for a proof net `π` and
a scalar `r`, `λ_π + r` is a uniform point exactly when the focus absorbs `r`. Lemma S0 gives one
way; for the other, (H4) with `g = 0` gives for each accepted `f` a test that meets `λ_π + r` in
`f + r`. -/
theorem linkSeries_add_mem_uniformPoints_iff {I : Set (Interpretation q s)}
    (hI : ∀ T ∈ I, T.Snake atom) {G : Formula Sym} {Γ : ℕ → Set Ser}
    (hreg : HasRegisters atom I G Γ) (hΓ₀ : (0 : Ser) ∈ Γ 0) {L : Finset (Sym × Sym)}
    (hL : IsProofNet atom s G L) {r : Ser} (hr : IsScalar r) :
    linkSeries L + r ∈ uniformPoints I G ↔ Absorbs q r := by
  constructor
  · intro hu f hf hqf
    obtain ⟨T, hT, x, hx, hfx⟩ := hreg 0 L hL.countedProofLinking f hf hqf 0 hΓ₀
    have h := (T.isTight G).meet (hu T hT) hx
    rwa [execute_add_add_of_isScalar _ _ hr, hfx, add_zero] at h
  · intro habs T hT
    exact add_mem_points_of_absorbs T (IsProofNet.linkSeries_mem_uniformPoints hI hL T hT) hr habs

/-- **Theorem U (2)** (the targets of Theorem 5.84 (LOG-194)): under (H4), if `λ_π + r` is a
uniform point for a mix net `π` that is not a proof net, the focus absorbs a scalar other than
`0`. A proof of `π` (Fleury and Retoré) uses `m ≥ 1` mix rules, so the focus absorbs `g + r` for
every `g ∈ Γ_m`; were all of them `0`, two distinct `g` and `g'` would both be inverses of `r`,
and `g = g + (g' + r) = g' + (g + r) = g'`. -/
theorem exists_absorbs_ne_zero {I : Set (Interpretation q s)} {G : Formula Sym}
    {Γ : ℕ → Set Ser} (hreg : HasRegisters atom I G Γ) (hΓs : ∀ m, ∀ g ∈ Γ m, IsScalar g)
    (hΓ₂ : ∀ m, 0 < m → ∃ g ∈ Γ m, ∃ g' ∈ Γ m, g ≠ g') {L : Finset (Sym × Sym)}
    (hL : IsMixNet atom s G L) (hn : ¬IsProofNet atom s G L) {r : Ser} (hr : IsScalar r)
    (hu : linkSeries L + r ∈ uniformPoints I G) : ∃ c, IsScalar c ∧ c ≠ 0 ∧ Absorbs q c := by
  obtain ⟨m, hm⟩ := hL.exists_countedProofLinking
  have habs : ∀ g ∈ Γ m, Absorbs q (g + r) := by
    intro g hg f hf hqf
    obtain ⟨T, hT, x, hx, hfx⟩ := hreg m L hm f hf hqf g hg
    have h := (T.isTight G).meet (hu T hT) hx
    rwa [execute_add_add_of_isScalar _ _ hr, hfx, add_assoc] at h
  obtain ⟨g, hg, g', hg', hne⟩ := hΓ₂ m (hL.pos_of_countedProofLinking hn hm)
  by_contra hcon
  have h0 : ∀ g ∈ Γ m, g + r = 0 := fun g hg => by
    by_contra h
    exact hcon ⟨g + r, (hΓs m g hg).add hr, h, habs g hg⟩
  apply hne
  calc g = g + (g' + r) := by rw [h0 g' hg', add_zero]
    _ = g' + (g + r) := by abel
    _ = g' := by rw [h0 g hg, add_zero]

/-- **Theorem U (3)** (the targets of Theorem 5.84 (LOG-194)): under (H1) to (H3), every uniform
point of a formula with distinct leaves is `λ_π + r` with `r ∈ M₀` and `π` a mix net. If `π` were
not a mix net, the trap test of (H3) would be shiftable in an interpretation of the class, by
Lemma U2, and meet the point `λ_π + r` in `K_L`, against (CY). -/
theorem exists_isMixNet_of_mem_uniformPoints (S : ShiftSystem q) {I : Set (Interpretation q s)}
    {G : Formula Sym} (hG : G.DistinctLeaves) {M₀ : Set Ser} (hM₀ : ∀ r ∈ M₀, IsScalar r)
    (hshape : HasShapes atom I G M₀) (htrap : HasTraps atom S I G M₀) {u : Ser}
    (hu : u ∈ uniformPoints I G) :
    ∃ L r, IsMixNet atom s G L ∧ r ∈ M₀ ∧ u = linkSeries L + r := by
  obtain ⟨L, r, hL, hr, rfl⟩ := hshape u hu
  refine ⟨L, r, ?_, hr, rfl⟩
  by_contra hmix
  obtain ⟨D, T, hT, θ, hθ, hcy⟩ := htrap L hL hmix
  have h := θ.execute_mem_acceptedWith hθ hG (hu T hT)
  rw [execute_add_add_of_isScalar _ _ (hM₀ r hr)] at h
  exact hcy r hr h

/-- **Theorem U (4)** (the targets of Theorem 5.84 (LOG-194)): under (H1) to (H5), the uniform
points of a formula with distinct leaves are exactly the series of its proof nets. By (3), a
uniform point is `λ_π + r` with `π` a mix net; by (2) and (H5), `π` is a proof net; by (1) and
(H5), `r = 0`. Conversely, proof nets give uniform points by Lemma S0. -/
theorem uniformPoints_eq (S : ShiftSystem q) {I : Set (Interpretation q s)}
    (hI : ∀ T ∈ I, T.Snake atom) {G : Formula Sym} (hG : G.DistinctLeaves) {M₀ : Set Ser}
    (hM₀ : ∀ r ∈ M₀, IsScalar r) (hshape : HasShapes atom I G M₀)
    (htrap : HasTraps atom S I G M₀) {Γ : ℕ → Set Ser} (hreg : HasRegisters atom I G Γ)
    (hΓs : ∀ m, ∀ g ∈ Γ m, IsScalar g) (hΓ₀ : (0 : Ser) ∈ Γ 0)
    (hΓ₂ : ∀ m, 0 < m → ∃ g ∈ Γ m, ∃ g' ∈ Γ m, g ≠ g')
    (hstab : ∀ c, IsScalar c → Absorbs q c → c = 0) :
    uniformPoints I G = {u | ∃ L, IsProofNet atom s G L ∧ u = linkSeries L} := by
  ext u
  constructor
  · intro hu
    obtain ⟨L, r, hL, hr, rfl⟩ := exists_isMixNet_of_mem_uniformPoints S hG hM₀ hshape htrap hu
    have hr' := hM₀ r hr
    have hpn : IsProofNet atom s G L := by
      by_contra hn
      obtain ⟨c, hc, hc0, habs⟩ := exists_absorbs_ne_zero hreg hΓs hΓ₂ hL hn hr' hu
      exact hc0 (hstab c hc habs)
    have hr0 : r = 0 :=
      hstab r hr' ((linkSeries_add_mem_uniformPoints_iff hI hreg hΓ₀ hpn hr').1 hu)
    exact ⟨L, hpn, by rw [hr0, add_zero]⟩
  · rintro ⟨L, hL, rfl⟩
    exact IsProofNet.linkSeries_mem_uniformPoints hI hL

end Contraction.UniformPoints
