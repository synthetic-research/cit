import TranscendentalSyntax.Width.BinaryClauses.CappedProgrammes
import TranscendentalSyntaxMathlib.ExecutionRules.Subcategories
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Calculus

/-!
# Two compact closed subcategories of Prog at 1

Paper IV (Resources), Theorem 3.2 (RES-012), "Two compact closed subcategories": for `k = 1` or
`k = 2`, the morphisms of `Prog` at 1 whose clauses are each the empty configuration `[ ]` or a
balanced flow of rank at most `k` form a compact closed subcategory `Prog_k` of `Prog`, with the
composition, the identities, the tensor product, the unit, the duals, and the units and counits
of the duality of `Prog`; its scalars are the series `λ[ ]`, for `λ ∈ [0, ∞]`.

**Clauses.** A configuration is *capped* (`Configuration.Capped k`) when a list of it is `[ ]` or
a balanced flow of rank at most `k`, with its two literals in either order: the core's
`CappedClause k`, which does not depend on the list, since it is closed under variants
(`CappedClause.of_variant`). The rank is the number of variables of an argument, each occurring
once in each argument (linear, with the same depths: `cappedRule k`). A series is capped
(`Series.Capped k`) when its clauses, the configurations of nonzero weight, are.

**Closure.** Capped series are closed under the operations that build `Prog`: sums, the wires,
which are balanced flows of rank `1`, relabelling the heads along a map, which leaves terms
alone, in both directions along an injection (`Configuration.Capped.mapSymbols`,
`Configuration.Capped.of_mapSymbols`), and execution, for `k ≤ 2`
(`Series.Capped.execution`): a class of nonzero weight has only instances of clauses of nonzero
weight, and its residual is `[ ]` or a balanced flow of rank at most `k` by the core's
`accepted_cappedClause`, the step *Composition* of the proof of the theorem. So for `1 ≤ k ≤ 2`
the capped sorted series are a closed property of series (`cappedSeries`), and
`TranscendentalSyntaxMathlib/ExecutionRules/Subcategories.lean` makes their morphisms a compact
closed subcategory (`CappedProg`, `CappedProg.symmetricCategory`, `CappedProg.rigidCategory`),
whose structure is that of `Prog`, with a faithful inclusion into `CalculusProg Γ`
(`CappedProg.inclusion`).

**Scalars.** A scalar of `Prog_k` lies on the empty interface, so its clauses have no literal; a
capped configuration without literal is `[ ]`. So the scalars are the series `λ[ ]`
(`CappedProg.scalar`), one for each `λ ∈ [0, ∞]` (`CappedProg.scalarEquiv`).

The theorem is about `Prog` at 1 of `TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Calculus.lean`,
`CalculusProg Γ`, with its interfaces as finite types of ports and its series sorted, with the
symbols inside terms in a fixed type `Γ`.

Uses, from the core: `ResourceInteraction.CappedClause`, `CappedClause.of_variant`,
`accepted_cappedClause`, `ResourceClosure.cappedRule`, `ResourceClosure.Profile`,
`ResourceClosure.measure`, `ResourceOverlay.Linear`, `ResourceOverlay.Disjoint`,
`ResourceOverlay.holes`, `Term.Absent`, `Execution.rep_accepted`. From this package:
`Logic.ClosedSeries`, `Logic.Prog`, `CalculusProg`, `SortedSeries` with `mapHeads`, `wire`,
`execute` and their values, `Series.execution`, `Programme.residual`, `Programme.classWeight`,
`Programme.weight_ne_zero_of_mem`, `Series.pushforward`, `Configuration.mapSymbols`,
`Term.mapSymbols`, `Series.single`, `mk_eq_mk_iff_clauseVariant`.
-/

open TranscendentalSyntax ResourceInteraction ResourceClosure
open CategoryTheory MonoidalCategory
open scoped ENNReal

universe u v

/-! ## Balanced flows under maps of symbols -/

namespace Contraction.AtOne

section Symbols

variable {S : Type u} {S' : Type v}

theorem Term.absent_mapSymbols_iff (f : S → S') (x : ℕ) (t : Term S) :
    Term.Absent x (Term.mapSymbols f t) ↔ Term.Absent x t := by
  induction t with
  | var y => exact Iff.rfl
  | symbol a => exact Iff.rfl
  | pair t t' h h' => exact and_congr h h'

theorem linear_mapSymbols_iff (f : S → S') (t : Term S) :
    ResourceOverlay.Linear (Term.mapSymbols f t) ↔ ResourceOverlay.Linear t := by
  induction t with
  | var y => exact Iff.rfl
  | symbol a => exact Iff.rfl
  | pair t t' h h' =>
    refine and_congr h (and_congr h' ?_)
    simp only [ResourceOverlay.Disjoint, Term.absent_mapSymbols_iff]

theorem measure_mapSymbols (f : S → S') (g : ℕ → ℕ → ℕ) (d : ℕ) (t : Term S) :
    ResourceClosure.measure g d (Term.mapSymbols f t) = ResourceClosure.measure g d t := by
  induction t generalizing d with
  | var y => rfl
  | symbol a => rfl
  | pair t t' h h' => simp only [Term.mapSymbols_pair, ResourceClosure.measure, h, h']

theorem holes_mapSymbols (f : S → S') (t : Term S) :
    ResourceOverlay.holes (Term.mapSymbols f t) = ResourceOverlay.holes t := by
  induction t with
  | var y => rfl
  | symbol a => rfl
  | pair t t' h h' => simp only [Term.mapSymbols_pair, ResourceOverlay.holes, h, h']

/-- A map of symbols keeps and reflects the balanced flows of rank at most `k`: linearity, the
depths of the variables and their number do not see symbols. -/
theorem cappedRule_mapSymbols_iff {k : ℕ} (f : S → S') (a b : Term S) :
    cappedRule k (Term.mapSymbols f a) (Term.mapSymbols f b) ↔ cappedRule k a b := by
  simp only [cappedRule, Profile, linear_mapSymbols_iff, measure_mapSymbols, holes_mapSymbols]

/-- The image of a capped clause along maps of symbols is capped. -/
theorem cappedClause_mapSymbols {k : ℕ} (φ ψ : S → S') {L : Clause S}
    (h : CappedClause k L) : CappedClause k (Clause.mapSymbols φ ψ L) := by
  rcases h with rfl | ⟨a, b, ha, hb, hcap, hp⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨Literal.mapSymbols φ ψ a, Literal.mapSymbols φ ψ b, ha, hb,
      (cappedRule_mapSymbols_iff ψ a.arg b.arg).2 hcap, ?_⟩
    simpa [Clause.mapSymbols, Item.mapSymbols] using hp.map (Item.mapSymbols φ ψ)

/-- The item of a literal is the image of an item only if that item is a literal. -/
theorem Item.eq_literal_of_mapSymbols {φ ψ : S → S'} {x : Item S} {a' : Literal S'}
    (h : Item.mapSymbols φ ψ x = .literal a') :
    ∃ a, x = .literal a ∧ Literal.mapSymbols φ ψ a = a' := by
  cases x with
  | term t => cases h
  | literal a => exact ⟨a, rfl, Item.literal.inj h⟩

/-- A clause whose image along maps of symbols is capped is capped. -/
theorem cappedClause_of_mapSymbols {k : ℕ} {φ ψ : S → S'} {L : Clause S}
    (h : CappedClause k (Clause.mapSymbols φ ψ L)) : CappedClause k L := by
  rcases h with h | ⟨a', b', ha', hb', hcap', hp'⟩
  · exact Or.inl (List.map_eq_nil_iff.1 h)
  · have hlen : L.length = 2 := by simpa [Clause.mapSymbols] using hp'.length_eq
    match L, hlen with
    | [x, y], _ =>
      simp only [Clause.mapSymbols, List.map_cons, List.map_nil] at hp'
      have hx : Item.mapSymbols φ ψ x ∈ [Item.literal a', Item.literal b'] :=
        hp'.subset (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · -- `x` goes to the negative literal and `y` to the positive one
        have hy : [Item.mapSymbols φ ψ y].Perm [Item.literal b'] := by
          rw [hx] at hp'
          exact hp'.cons_inv
        have hy' := List.singleton_perm_singleton.1 hy
        obtain ⟨a, rfl, rfl⟩ := Item.eq_literal_of_mapSymbols hx
        obtain ⟨b, rfl, rfl⟩ := Item.eq_literal_of_mapSymbols hy'
        exact Or.inr ⟨a, b, ha', hb', (cappedRule_mapSymbols_iff ψ a.arg b.arg).1 hcap',
          List.Perm.refl _⟩
      · -- `x` goes to the positive literal and `y` to the negative one
        have hy : [Item.mapSymbols φ ψ y].Perm [Item.literal a'] := by
          rw [hx] at hp'
          exact (hp'.trans (List.Perm.swap _ _ [])).cons_inv
        have hy' := List.singleton_perm_singleton.1 hy
        obtain ⟨b, rfl, rfl⟩ := Item.eq_literal_of_mapSymbols hx
        obtain ⟨a, rfl, rfl⟩ := Item.eq_literal_of_mapSymbols hy'
        exact Or.inr ⟨a, b, ha', hb', (cappedRule_mapSymbols_iff ψ a.arg b.arg).1 hcap',
          List.Perm.swap _ _ []⟩

end Symbols

end Contraction.AtOne

/-! ## Capped configurations -/

namespace Contraction

section Capped

variable {S S' : Type u}

/-- A configuration is **capped** at `k` when a list of it is `[ ]` or a balanced flow of rank
at most `k`, with its literals in either order. -/
def Configuration.Capped (k : ℕ) (E : Configuration S) : Prop :=
  ∃ L, Configuration.mk L = E ∧ CappedClause k L

theorem Configuration.capped_mk {k : ℕ} {L : Clause S} :
    (Configuration.mk L).Capped k ↔ CappedClause k L :=
  ⟨fun ⟨_, hL', h⟩ => h.of_variant (mk_eq_mk_iff_clauseVariant.1 hL'), fun h => ⟨L, rfl, h⟩⟩

theorem Configuration.Capped.mapSymbols {k : ℕ} (φ ψ : S → S') {E : Configuration S}
    (h : E.Capped k) : (E.mapSymbols φ ψ).Capped k := by
  obtain ⟨L, rfl, hL⟩ := h
  rw [Configuration.mapSymbols_mk]
  exact Configuration.capped_mk.2 (AtOne.cappedClause_mapSymbols φ ψ hL)

theorem Configuration.Capped.of_mapSymbols {k : ℕ} {φ ψ : S → S'} {E : Configuration S}
    (h : (E.mapSymbols φ ψ).Capped k) : E.Capped k := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  rw [Configuration.mapSymbols_mk, Configuration.capped_mk] at h
  exact Configuration.capped_mk.2 (AtOne.cappedClause_of_mapSymbols h)

end Capped

end Contraction

/-! ## Capped series -/

namespace Contraction.AtOne

section Series

variable {S : Type u}

/-- A series is **capped** at `k` when its clauses, the configurations of nonzero weight, are. -/
def Series.Capped (k : ℕ) (σ : Series S) : Prop :=
  ∀ E, σ E ≠ 0 → E.Capped k

/-- **Execution keeps series capped at `k ≤ 2`**: the step *Composition* of the proof of
Theorem 3.2 (RES-012) of Paper IV. A class of nonzero weight has only instances of clauses of
nonzero weight, which are capped, and its residual is `[ ]` or a balanced flow of rank at most
`k` (`accepted_cappedClause`). -/
theorem Series.Capped.execution [DecidableEq S] {k : ℕ} (hk : k ≤ 2) {σ : Series S}
    (hσ : σ.Capped k) (R : Set S) : (σ.execution R).Capped k := by
  intro D hD
  obtain ⟨κ, hκ⟩ : ∃ κ : {κ : Execution σ.programme.clause (· ∈ R) .closed //
      σ.programme.residual R κ = D}, σ.programme.classWeight R κ.1 ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_not] at hno
    exact hD (tsum_eq_zero_iff.2 hno)
  rw [← κ.2, Programme.residual]
  refine Configuration.capped_mk.2 (accepted_cappedClause hk (fun E hE => ?_)
    (Execution.rep_accepted _ _ _ κ.1))
  have hE0 : σ E ≠ 0 := Programme.weight_ne_zero_of_mem hκ hE
  have h := hσ E hE0
  rw [← Configuration.mk_out E] at h
  exact Configuration.capped_mk.1 h

end Series

/-! ## Capped sorted series -/

namespace SortedSeries

variable {Γ α β : Type u}

theorem capped_wire {k : ℕ} (hk : 1 ≤ k) (a b : α) :
    (wire a b : SortedSeries Γ α).1.Capped k := by
  intro E hE
  rw [wire_val, Series.single_apply_ne_zero_iff one_ne_zero] at hE
  rw [hE, wireConfiguration, Configuration.capped_mk]
  exact Or.inr ⟨⟨.neg, Sum.inl a, .var 0⟩, ⟨.pos, Sum.inl b, .var 0⟩, rfl, rfl,
    ⟨trivial, trivial, fun _ => rfl, hk, hk⟩, List.Perm.refl _⟩

theorem capped_mapHeads {k : ℕ} (f : α → β) {σ : SortedSeries Γ α} (h : σ.1.Capped k) :
    (mapHeads f σ).1.Capped k := by
  intro D hD
  rw [mapHeads_val] at hD
  obtain ⟨E, rfl, hE⟩ := Series.exists_of_pushforward_ne_zero hD
  exact (h E hE).mapSymbols _ _

theorem capped_of_mapHeads {k : ℕ} {f : α → β} (hf : Function.Injective f)
    {σ : SortedSeries Γ α} (h : (mapHeads f σ).1.Capped k) : σ.1.Capped k := by
  intro E hE
  have hF := Configuration.mapSymbols_injective (injective_sumMap (Γ := Γ) hf)
    (injective_sumMap hf)
  refine Configuration.Capped.of_mapSymbols (φ := Sum.map f id) (ψ := Sum.map f id) (h _ ?_)
  rw [mapHeads_val, Series.pushforward_apply_of_injective hF]
  exact hE

theorem capped_execute {k : ℕ} (hk : k ≤ 2) (R : Set α) {σ : SortedSeries Γ α}
    (h : σ.1.Capped k) : (execute R σ).1.Capped k := by
  classical
  rw [execute_val]
  exact h.execution hk _

end SortedSeries

/-! ## The subcategories -/

/-- **The capped sorted series** at `k`, for `1 ≤ k ≤ 2`: they hold `0` and the wires and are
closed under sums, relabelling in both directions and execution. -/
noncomputable def cappedSeries (Γ : Type u) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
    Logic.ClosedSeries (SortedSeries Γ) where
  Mem σ := σ.1.Capped k
  zero_mem := fun _ hE => (hE rfl).elim
  add_mem {_ σ τ} hσ hτ E hE := by
    by_cases h : σ.1 E = 0
    · refine hτ E fun h' => hE ?_
      show σ.1 E + τ.1 E = 0
      rw [h, h', add_zero]
    · exact hσ E h
  wire_mem a b := SortedSeries.capped_wire hk₁ a b
  relabel_mem e _ h := SortedSeries.capped_mapHeads e h
  of_relabel_mem e _ h := SortedSeries.capped_of_mapHeads e.injective h
  execute_mem R _ h := SortedSeries.capped_execute hk₂ R h

/-- **`Prog_k`** (Theorem 3.2, RES-012, of Paper IV), for `k = 1` or `2`: the interfaces, and the
morphisms of `Prog` at 1 whose clauses are each `[ ]` or a balanced flow of rank at most `k`, a
wide subcategory of `Prog` with its composition and identities. -/
abbrev CappedProg (Γ : Type u) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :=
  WideSubcategory (cappedSeries Γ hk₁ hk₂).homs

namespace CappedProg

variable (Γ : Type u) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2)

/-- **Theorem 3.2 (RES-012) of Paper IV, the symmetric monoidal structure**: `Prog_k` has the
tensor product, the unit and the associativity, unit and symmetry isomorphisms of `Prog`. -/
noncomputable instance symmetricCategory : SymmetricCategory (CappedProg Γ hk₁ hk₂) :=
  inferInstance

/-- **Theorem 3.2 (RES-012) of Paper IV, the duals**: every interface has its dual `R*` on both
sides in `Prog_k`, with the units and counits of the duality of `Prog`
(`Logic.ClosedSeries.coevaluation_hom`, `Logic.ClosedSeries.evaluation_hom`). With
`symmetricCategory`, `Prog_k` is compact closed. -/
noncomputable instance rigidCategory : RigidCategory (CappedProg Γ hk₁ hk₂) :=
  inferInstance

/-- **`Prog_k` is a subcategory of Prog at 1** (`CalculusProg Γ`): the inclusion is the identity
on objects and on morphisms, and faithful; the tensor product, the unit, the duals and the units
and counits of `Prog_k` are those of `CalculusProg Γ`. -/
noncomputable abbrev inclusion : CappedProg Γ hk₁ hk₂ ⥤ CalculusProg Γ :=
  wideSubcategoryInclusion _

example : (inclusion Γ hk₁ hk₂).Faithful := inferInstance

/-- The series `w[ ]`, a scalar of `Prog_k`, for `w ∈ [0, ∞]`. -/
noncomputable def scalar (w : ℝ≥0∞) : 𝟙_ (CappedProg Γ hk₁ hk₂) ⟶ 𝟙_ (CappedProg Γ hk₁ hk₂) where
  hom :=
    { series := ⟨Series.single (Configuration.mk []) w, mem_sortedSubmonoid.2 fun E hE => by
        classical
        have hE' : E = Configuration.mk [] := by
          by_contra h
          exact hE (by simp [Series.single, h])
        rw [hE', Configuration.sorted_mk]
        intro x hx
        cases hx⟩
      liesOn := fun a => by rcases a with a | a <;> exact PEmpty.elim a }
  property := fun E hE => by
    classical
    have hE' : E = Configuration.mk [] := by
      by_contra h
      exact hE (by simp [Series.single, h])
    rw [hE', Configuration.capped_mk]
    exact Or.inl rfl

theorem scalar_series (w : ℝ≥0∞) :
    (scalar Γ hk₁ hk₂ w).hom.series.1 = Series.single (Configuration.mk []) w := rfl

/-- **Every scalar of `Prog_k` is `w[ ]`**, with `w` its weight at `[ ]`: a capped configuration
on the empty interface has no literal, so it is `[ ]`. -/
theorem eq_scalar (s : 𝟙_ (CappedProg Γ hk₁ hk₂) ⟶ 𝟙_ (CappedProg Γ hk₁ hk₂)) :
    s = scalar Γ hk₁ hk₂ (s.hom.series.1 (Configuration.mk [])) := by
  classical
  ext1
  apply Logic.Prog.Hom.ext
  apply Subtype.ext
  funext E
  rw [scalar_series]
  by_cases hE : E = Configuration.mk []
  · subst hE
    simp [Series.single]
  · rw [show Series.single (Configuration.mk []) (s.hom.series.1 (Configuration.mk [])) E = 0 by
      simp [Series.single, hE]]
    by_contra h
    have hcap : s.hom.series.1.Capped k := s.property
    obtain ⟨L, rfl, hL⟩ := hcap E h
    rcases hL with rfl | ⟨a, b, -, -, -, hp⟩
    · exact hE rfl
    · have hs := s.hom.series.sorted h
      rw [Configuration.sorted_mk] at hs
      obtain ⟨⟨p, -⟩, -⟩ := hs (.literal a) (hp.symm.subset (by simp))
      rcases p with p | p <;> exact PEmpty.elim p

/-- **Theorem 3.2 (RES-012) of Paper IV, the scalars**: the scalars of `Prog_k` are the series
`w[ ]`, one for each `w ∈ [0, ∞]`. -/
noncomputable def scalarEquiv :
    (𝟙_ (CappedProg Γ hk₁ hk₂) ⟶ 𝟙_ (CappedProg Γ hk₁ hk₂)) ≃ ℝ≥0∞ where
  toFun s := s.hom.series.1 (Configuration.mk [])
  invFun := scalar Γ hk₁ hk₂
  left_inv s := (eq_scalar Γ hk₁ hk₂ s).symm
  right_inv w := by
    classical
    simp [scalar_series, Series.single]

end CappedProg

end Contraction.AtOne
