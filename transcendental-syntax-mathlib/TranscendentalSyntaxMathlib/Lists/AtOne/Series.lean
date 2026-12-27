import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Algebra
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Matching
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Weights
import TranscendentalSyntax.Execution.Invariance

/-!
# Series at 1 and their execution

Paper III at 964c2c6a, Definition 2.2 (LOG-002, programmes and interactions) and Definition 2.5
(LOG-005, series at 1), read on the core's interactions and executions.

* **Configurations** are the package's (`Contraction.Configuration`): lists of items up to a
  renaming of the variables by a bijection and a permutation of the positions, Paper III's
  configurations. The core compares lists as *variants* instead (`Clause.Variant`: each is, up to
  order, an instance of the other). The two relations agree (`variant_iff_clauseVariant`), so a
  configuration is also a class of lists under the core's variants
  (`mk_eq_mk_iff_clauseVariant`). The bijection of the variables is the substitution that
  carries one list onto the other, which is a renaming on the variables of the list
  (`exists_perm_of_subst_perm`).
* **Heads.** The signs and symbols of the literals of a configuration (`Configuration.heads`),
  which variants keep. A configuration has no literal on `R` when it is `R`-free, the package's
  `Configuration.Free R` (Paper II's Definition "A-free"). The heads of a product are those of
  its factors, and those of a power lie among those of the configuration
  (`Configuration.heads_mul`, `Configuration.heads_pow_subset`).
* **Literals at a symbol** (`literalAt`, `countAt`, `Configuration.literalCount`): the number of
  literals at a symbol of a configuration, that of any of its lists, which variants keep. It adds
  up under the product (`Configuration.literalCount_mul`, `Configuration.literalCount_prod`,
  `Configuration.literalCount_pow`), and a multiset has those of its items
  (`Configuration.literalCount_ofMultiset`).
* **Series at 1** (`Series`): a weight in `[0, ∞]` for each configuration, with the sum, the
  multiplication by numbers and the empty series `0` of functions, configuration by
  configuration (in `ℝ≥0∞`, `0 · ∞ = 0`). The *augmentation* (`Series.augmentation`) is the
  sum of the weights, a *scalar* (`Series.IsScalar`) a series without literals. A series *has
  no literal on `R`* (`Series.NoLiteralOn`) when its clauses, the configurations of nonzero
  weight, are `R`-free, and it *lies on* a set of signed symbols (`Series.LiesOn`) when the
  heads of its clauses lie in it.
* **Programmes at 1** (`Programme`): a list and a weight in `[0, ∞]` for each index, of any type.
  Degrees play no part at 1 and are left out. A programme *presents* the series whose weight at
  `E` is the sum of the weights of the indices whose list is a list of `E`
  (`Programme.series`, `Programme.Presents`).
* **Execution** (`Programme.execution`). The classes are those of the core's execution under
  closure, `Execution P.clause (· ∈ R) .closed` (Paper III's accepted interactions; see
  `TranscendentalSyntaxMathlib.Lists.AtOne.Completeness` for their reading as executions of core programmes). A class has
  the configuration of its resolvent (`Programme.residual`) and the weight
  `w(Γ)/|Aut Γ|` (`Programme.classWeight`, the package's `groupoidWeight`, with `|Aut Γ|` counted
  on the instances, `InstanceIso.autCard`). The execution sums, at each configuration `D`, the
  weights of the classes with the residual `D`, a sum in `[0, ∞]` that always has a value.
* **The programme of a series** (`Series.programme`): one index for each configuration `E`, with a
  fixed list of it and the weight `σ(E)`. Paper III's Definition 2.5 takes one index for each
  clause; the configurations of weight `0` add classes of weight `0` only, and the two
  programmes present the same series (`Series.programme_presents`,
  `Series.clauseProgramme_presents`),
  so they execute alike by (X1) (`TranscendentalSyntaxMathlib.Lists.AtOne.Presentation`). The *execution* of a
  series (`Series.execution`, Paper III's `σ_R`) is the execution of its programme.
* **Classes do not depend on representatives.** The residual and the weight of the class of an
  accepted interaction are its own (`Programme.residual_mk`, `Programme.classWeight_mk`).

Core declarations used: `Execution`, `Execution.rep`, `Execution.resolvent`,
`Execution.resolvent_mk_variant`, `Execution.isomorphic_rep`, `Clause.renamed_of_perm`,
`Item.rename`. Package declarations used: `Configuration`, `Configuration.Free`, `Item.head`,
`exists_perm_extend`, `groupoidWeight`, `groupoidWeight_eq_of_isomorphic`,
`linksAtInstances_of_admissible`, `Variant`, `Configuration.ind`, `Configuration.mk_mul_mk`,
`Configuration.mulRep`, `Configuration.ofMultiset`.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Configurations and the core's variants -/

section Configurations

variable {Symbol : Type u}

/-- **A substitution undone up to order is a renaming.** If `ρ` followed by `σ` carries a list
onto a permutation of itself, then `ρ` agrees on the variables of the list with a bijection of
the variables. -/
theorem exists_perm_of_subst_perm {L : Clause Symbol} {ρ σ : ℕ → Term Symbol}
    (hθ : (L.subst fun y => (ρ y).subst σ).Perm L) :
    ∃ π : Equiv.Perm ℕ, ∀ x ∈ L.vars, ρ x = .var (π x) := by
  classical
  obtain ⟨hvar, hinj⟩ := Clause.renamed_of_perm hθ
  have hρvar : ∀ x ∈ L.vars, ∃ y, ρ x = .var y := by
    intro x hx
    obtain ⟨y, hy⟩ := hvar x hx
    cases hρx : ρ x with
    | var z => exact ⟨z, rfl⟩
    | symbol s => simp [hρx] at hy
    | pair a b => simp [hρx] at hy
  let g : ℕ → ℕ := fun x => match ρ x with
    | .var y => y
    | _ => 0
  have hg : ∀ x ∈ L.vars, ρ x = .var (g x) := by
    intro x hx
    obtain ⟨y, hy⟩ := hρvar x hx
    simp [g, hy]
  have hginj : Set.InjOn g (L.vars.toFinset : Set ℕ) := by
    intro x hx x' hx' he
    simp only [Finset.mem_coe, List.mem_toFinset] at hx hx'
    exact hinj x hx x' hx' (by simp [hg x hx, hg x' hx', he])
  obtain ⟨π, hπ, -⟩ := exists_perm_extend (S := L.vars.toFinset)
    (V := L.vars.toFinset ∪ L.vars.toFinset.image g) (f := g) Finset.subset_union_left
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem g hx)) hginj
  refine ⟨π, fun x hx => ?_⟩
  rw [hπ x (List.mem_toFinset.2 hx), hg x hx]

/-- The core's variants are variants: two lists that are, up to order, instances of each other
differ by a bijection of the variables and a permutation. -/
theorem variant_of_clauseVariant {L L' : Clause Symbol} (h : Clause.Variant L L') :
    Variant L L' := by
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := h
  obtain ⟨π, hπ⟩ := exists_perm_of_subst_perm (L := L) (ρ := ρ) (σ := σ) (by
    rw [← Clause.subst_subst]
    exact (hρ.map (Item.subst σ)).trans hσ)
  refine ⟨π, ?_⟩
  have hmap : L.map (Item.rename π) = L.subst ρ :=
    List.map_congr_left fun x hx => Item.subst_congr fun y hy =>
      (hπ y (Clause.mem_vars.2 ⟨x, hx, hy⟩)).symm
  rw [hmap]
  exact hρ

/-- **Configurations are the core's variant classes.** Two lists are variants in the package's
sense (a bijection of the variables and a permutation) exactly when they are variants in the
core's sense (instances of each other up to order). -/
theorem variant_iff_clauseVariant {L L' : Clause Symbol} : Variant L L' ↔ Clause.Variant L L' :=
  ⟨Variant.clauseVariant, variant_of_clauseVariant⟩

theorem mk_eq_mk_iff_clauseVariant {L L' : Clause Symbol} :
    Configuration.mk L = Configuration.mk L' ↔ Clause.Variant L L' :=
  Configuration.mk_eq_mk.trans variant_iff_clauseVariant

theorem mk_eq_mk_of_clauseVariant {L L' : Clause Symbol} (h : Clause.Variant L L') :
    Configuration.mk L = Configuration.mk L' :=
  mk_eq_mk_iff_clauseVariant.2 h

/-- A fixed list of a configuration. -/
noncomputable def Configuration.out (E : Configuration Symbol) : Clause Symbol :=
  Quotient.out E

@[simp] theorem Configuration.mk_out (E : Configuration Symbol) :
    Configuration.mk (Configuration.out E) = E :=
  Quotient.out_eq E

/-- The fixed list of the configuration of a list is a variant of it. -/
theorem clauseVariant_out_mk (L : Clause Symbol) :
    Clause.Variant L (Configuration.out (Configuration.mk L)) :=
  mk_eq_mk_iff_clauseVariant.1 (Configuration.mk_out _).symm

/-! ## Heads -/

/-- The signs and symbols of the literals of a list. -/
def listHeads (L : Clause Symbol) : Set (Sign × Symbol) :=
  {p | ∃ x ∈ L, Item.head x = some p}

theorem listHeads_of_variant {L L' : Clause Symbol} (h : Variant L L') :
    listHeads L = listHeads L' := by
  obtain ⟨σ, hσ⟩ := h
  ext p
  show (∃ x ∈ L, Item.head x = some p) ↔ ∃ x ∈ L', Item.head x = some p
  constructor
  · rintro ⟨x, hx, hp⟩
    exact ⟨x.rename σ, hσ.subset (List.mem_map_of_mem hx), by rw [Item.head_rename, hp]⟩
  · rintro ⟨y, hy, hp⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hσ.symm.subset hy)
    exact ⟨x, hx, by rw [← Item.head_rename, hp]⟩

/-- The *heads* of a configuration: the signs and symbols of its literals. -/
def Configuration.heads (E : Configuration Symbol) : Set (Sign × Symbol) :=
  Quotient.liftOn E listHeads fun _ _ h => listHeads_of_variant h

@[simp] theorem Configuration.heads_mk (L : Clause Symbol) :
    Configuration.heads (Configuration.mk L) = listHeads L :=
  rfl

/-- A configuration is `R`-free exactly when none of its heads has a symbol in `R`. -/
theorem Configuration.free_iff_heads {R : Set Symbol} {E : Configuration Symbol} :
    E.Free R ↔ ∀ p ∈ E.heads, p.2 ∉ R := by
  induction E using Configuration.ind with | h L => ?_
  rw [Configuration.free_mk, Configuration.heads_mk]
  show ListFree R L ↔ ∀ p : Sign × Symbol, (∃ x ∈ L, Item.head x = some p) → p.2 ∉ R
  constructor
  · rintro hL ⟨s, f⟩ ⟨x, hx, hp⟩ hf
    exact hL x hx (isLiteralOn_iff_head.2 ⟨s, f, hp, hf⟩)
  · intro h x hx hl
    obtain ⟨s, f, hp, hf⟩ := isLiteralOn_iff_head.1 hl
    exact h (s, f) ⟨x, hx, hp⟩ hf

/-- The heads of a product are those of its two factors. -/
theorem Configuration.heads_mul (C D : Configuration Symbol) :
    (C * D).heads = C.heads ∪ D.heads := by
  induction C using Configuration.ind with | h L => ?_
  induction D using Configuration.ind with | h L' => ?_
  obtain ⟨L'', hL'', hap⟩ := Configuration.exists_apart L' L
  rw [← hL'', Configuration.mk_mul_mk_of_apart hap, Configuration.heads_mk,
    Configuration.heads_mk, Configuration.heads_mk]
  ext p
  simp only [listHeads, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ⟨x, hx | hx, hp⟩
    · exact Or.inl ⟨x, hx, hp⟩
    · exact Or.inr ⟨x, hx, hp⟩
  · rintro (⟨x, hx, hp⟩ | ⟨x, hx, hp⟩)
    · exact ⟨x, Or.inl hx, hp⟩
    · exact ⟨x, Or.inr hx, hp⟩

/-- The empty configuration has no heads. -/
theorem Configuration.heads_one : (1 : Configuration Symbol).heads = ∅ := by
  rw [Configuration.one_def, Configuration.heads_mk]
  ext p
  simp [listHeads]

/-- The heads of a power lie among those of the configuration. -/
theorem Configuration.heads_pow_subset (K : Configuration Symbol) (n : ℕ) :
    (K ^ n).heads ⊆ K.heads := by
  induction n with
  | zero =>
    rw [pow_zero, Configuration.heads_one]
    exact Set.empty_subset _
  | succ n ih =>
    rw [pow_succ, Configuration.heads_mul]
    exact Set.union_subset ih subset_rfl

end Configurations

/-! ## Literals at a symbol -/

section LiteralCounts

variable {Symbol : Type u} [DecidableEq Symbol]

/-- Whether an item is a literal at the symbol `a`. -/
def literalAt (a : Symbol) : Item Symbol → Bool
  | .term _ => false
  | .literal x => decide (x.symbol = a)

@[simp] theorem literalAt_term (a : Symbol) (t : Term Symbol) : literalAt a (.term t) = false := rfl

@[simp] theorem literalAt_literal (a : Symbol) (x : Literal Symbol) :
    literalAt a (.literal x) = decide (x.symbol = a) := rfl

theorem literalAt_rename (a : Symbol) (f : ℕ → ℕ) (x : Item Symbol) :
    literalAt a (x.rename f) = literalAt a x := by
  cases x <;> rfl

theorem literalAt_eq_true {a : Symbol} {x : Item Symbol} :
    literalAt a x = true ↔ ∃ y : Literal Symbol, x = .literal y ∧ y.symbol = a := by
  cases x with
  | term t => simp
  | literal y => simp

/-- The number of literals at `a` of a list. -/
def countAt (a : Symbol) (L : Clause Symbol) : ℕ :=
  L.countP (literalAt a)

theorem countAt_map_rename (a : Symbol) (f : ℕ → ℕ) (L : Clause Symbol) :
    countAt a (L.map (Item.rename f)) = countAt a L := by
  rw [countAt, countAt, List.countP_map]
  congr 1
  funext x
  exact literalAt_rename a f x

theorem countAt_of_variant {a : Symbol} {L L' : Clause Symbol} (h : Variant L L') :
    countAt a L = countAt a L' := by
  obtain ⟨σ, hσ⟩ := h
  rw [← countAt_map_rename a σ L]
  exact List.Perm.countP_eq _ hσ

theorem countAt_singleton (a : Symbol) (x : Literal Symbol) :
    countAt a [.literal x] = if x.symbol = a then 1 else 0 := by
  by_cases h : x.symbol = a <;> simp [countAt, h]

namespace Configuration

/-- **The number of literals at `a` of a configuration**: that of any of its lists. -/
def literalCount (a : Symbol) (E : Configuration Symbol) : ℕ :=
  Quotient.liftOn E (countAt a) fun _ _ h => countAt_of_variant h

@[simp] theorem literalCount_mk (a : Symbol) (L : Clause Symbol) :
    (mk L).literalCount a = countAt a L := rfl

theorem literalCount_eq_countAt_out (a : Symbol) (E : Configuration Symbol) :
    E.literalCount a = countAt a (out E) := by
  conv_lhs => rw [← mk_out E]
  rfl

theorem literalCount_one (a : Symbol) : (1 : Configuration Symbol).literalCount a = 0 := rfl

/-- **The literals at `a` of a product are those of its factors.** -/
theorem literalCount_mul (a : Symbol) (C D : Configuration Symbol) :
    (C * D).literalCount a = C.literalCount a + D.literalCount a := by
  induction C using ind with | h L => ?_
  induction D using ind with | h L' => ?_
  rw [mk_mul_mk, literalCount_mk, literalCount_mk, literalCount_mk, mulRep, countAt,
    List.countP_append, ← countAt, ← countAt, countAt_map_rename]

theorem literalCount_prod {ι : Type*} (a : Symbol) (b : Finset ι) (f : ι → Configuration Symbol) :
    (∏ i ∈ b, f i).literalCount a = ∑ i ∈ b, (f i).literalCount a := by
  classical
  induction b using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, literalCount_one]
  | insert j b hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, literalCount_mul, ih]

/-- The literals at `a` of a power: `n` times those of the configuration. -/
theorem literalCount_pow (a : Symbol) (K : Configuration Symbol) (n : ℕ) :
    (K ^ n).literalCount a = n * K.literalCount a := by
  induction n with
  | zero => rw [pow_zero, literalCount_one, zero_mul]
  | succ n ih => rw [pow_succ, literalCount_mul, ih, add_one_mul]

/-- The literals at `a` of the configuration of a multiset: those of the multiset. -/
theorem literalCount_ofMultiset (a : Symbol) (m : Multiset (Item Symbol)) :
    (ofMultiset m).literalCount a = m.countP fun x => literalAt a x = true := by
  refine Quotient.inductionOn m fun L => ?_
  simp [countAt]

end Configuration

end LiteralCounts

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Series at 1 -/

/-- **Series at 1** (Paper III at 964c2c6a, Definition 2.5 (LOG-005)): a weight in `[0, ∞]` for
each configuration. They add, and are multiplied by numbers in `[0, ∞]`, configuration by
configuration; the empty series is `0`. -/
abbrev Series (Symbol : Type u) : Type u := Configuration Symbol → ℝ≥0∞

namespace Series

variable {Symbol : Type u}

/-- The *augmentation* of a series: the sum of its weights. -/
noncomputable def augmentation (σ : Series Symbol) : ℝ≥0∞ := ∑' E, σ E

/-- A series *has no literal on `R`* when its clauses, the configurations of nonzero weight, are
`R`-free. -/
def NoLiteralOn (σ : Series Symbol) (R : Set Symbol) : Prop :=
  ∀ E, σ E ≠ 0 → E.Free R

/-- A *scalar*: a series without literals. -/
def IsScalar (σ : Series Symbol) : Prop := σ.NoLiteralOn Set.univ

/-- A series *lies on* a set of signed symbols when the heads of its clauses lie in it. An
interface `R` of Paper III, with its signs, is such a set; a morphism `R → S` of `Prog` lies on
the set of `R*` and `S`. -/
def LiesOn (σ : Series Symbol) (H : Set (Sign × Symbol)) : Prop :=
  ∀ E, σ E ≠ 0 → E.heads ⊆ H

/-- The empty series lies on every set of signed symbols. -/
theorem liesOn_zero (H : Set (Sign × Symbol)) : (0 : Series Symbol).LiesOn H :=
  fun _ h => absurd rfl h

theorem NoLiteralOn.add {σ τ : Series Symbol} {R : Set Symbol} (hσ : σ.NoLiteralOn R)
    (hτ : τ.NoLiteralOn R) : (σ + τ).NoLiteralOn R := by
  intro E hE
  by_cases h : σ E = 0
  · exact hτ E fun h' => hE (by simp [h, h'])
  · exact hσ E h

theorem NoLiteralOn.mono {σ : Series Symbol} {R R' : Set Symbol} (h : σ.NoLiteralOn R)
    (hR : R' ⊆ R) : σ.NoLiteralOn R' := by
  intro E hE
  have := h E hE
  rw [Configuration.free_iff_heads] at this ⊢
  exact fun p hp hR' => this p hp (hR hR')

theorem IsScalar.noLiteralOn {σ : Series Symbol} (h : σ.IsScalar) (R : Set Symbol) :
    σ.NoLiteralOn R :=
  NoLiteralOn.mono h (Set.subset_univ R)

end Series

/-! ## Programmes at 1 -/

/-- **A programme at 1** (Paper III at 964c2c6a, Definition 2.2 (LOG-002)): a list and a weight in
`[0, ∞]` for each index, of any type. The degrees of Paper III's programmes play no part at 1. -/
structure Programme (Symbol : Type v) (I : Type u) where
  /-- The fixed list of the configuration of each index. -/
  clause : I → Clause Symbol
  /-- The weight of each index. -/
  weight : I → ℝ≥0∞

namespace Programme

variable {Symbol : Type v} {I : Type u} (P : Programme Symbol I)

/-- The series at 1 that a programme presents: at `E`, the sum of the weights of the indices
whose list is a list of `E` (Paper III at 964c2c6a, Definition 2.5 (LOG-005)). -/
noncomputable def series : Series Symbol :=
  fun E => ∑' i : {i // Configuration.mk (P.clause i) = E}, P.weight i

/-- A programme *presents* a series when its weights add up to those of the series. -/
def Presents (σ : Series Symbol) : Prop := P.series = σ

/-- The sum of two programmes: the indices of both, kept apart. -/
def sum {J : Type u} (Q : Programme Symbol J) : Programme Symbol (I ⊕ J) where
  clause := Sum.elim P.clause Q.clause
  weight := Sum.elim P.weight Q.weight

variable [DecidableEq Symbol]

/-- The configuration of the residual of a class: that of the resolvent of its representative. -/
noncomputable def residual (R : Set Symbol) (κ : Execution P.clause (· ∈ R) .closed) :
    Configuration Symbol :=
  Configuration.mk (Execution.resolvent P.clause (· ∈ R) .closed κ)

/-- The weight of a class, `w(Γ)/|Aut Γ|` at its representative. -/
noncomputable def classWeight (R : Set Symbol) (κ : Execution P.clause (· ∈ R) .closed) :
    ℝ≥0∞ :=
  groupoidWeight P.weight (Execution.rep P.clause (· ∈ R) .closed κ)

/-- **The execution at 1** of a programme on `R` (Paper III at 964c2c6a, Definition 2.2 (LOG-002),
item 5, and Definition 2.5 (LOG-005)): at each configuration `D`, the sum in `[0, ∞]` of the
weights `w(Γ)/|Aut Γ|` of the classes of accepted interactions on `R` with the residual `D`. -/
noncomputable def execution (R : Set Symbol) : Series Symbol :=
  fun D => ∑' κ : {κ : Execution P.clause (· ∈ R) .closed // P.residual R κ = D},
    P.classWeight R κ

theorem execution_apply (R : Set Symbol) (D : Configuration Symbol) :
    P.execution R D = ∑' κ : {κ : Execution P.clause (· ∈ R) .closed // P.residual R κ = D},
      P.classWeight R κ :=
  rfl

/-- The execution as a sum over all classes, of the indicator of those with the residual `D`. -/
theorem execution_eq_tsum (R : Set Symbol) (D : Configuration Symbol) :
    P.execution R D = ∑' κ, {κ | P.residual R κ = D}.indicator (P.classWeight R) κ :=
  tsum_subtype {κ | P.residual R κ = D} (P.classWeight R)

variable {P}

/-- The residual of the class of an accepted interaction is the configuration of its
resolvent. -/
theorem residual_mk {R : Set Symbol} {δ : Interaction I}
    (h : δ.Accepted P.clause (· ∈ R) .closed) :
    P.residual R (Execution.mk P.clause (· ∈ R) .closed δ h) =
      Configuration.mk (δ.resolvent P.clause) :=
  mk_eq_mk_of_clauseVariant (Execution.resolvent_mk_variant h)

omit [DecidableEq Symbol] in
/-- The weight of the class of an accepted interaction is its own weight `w(Γ)/|Aut Γ|`. -/
theorem classWeight_mk {R : Set Symbol} {δ : Interaction I}
    (h : δ.Accepted P.clause (· ∈ R) .closed) :
    P.classWeight R (Execution.mk P.clause (· ∈ R) .closed δ h) = groupoidWeight P.weight δ :=
  groupoidWeight_eq_of_isomorphic (linksAtInstances_of_admissible h.admissible)
    (linksAtInstances_of_admissible
      (Execution.rep_accepted P.clause (· ∈ R) .closed _).admissible)
    (Execution.isomorphic_rep P.clause (· ∈ R) .closed δ h)

end Programme

/-! ## The programme of a series and its execution -/

namespace Series

variable {Symbol : Type u}

/-- **The programme of a series**: one index for each configuration, with a fixed list of it and
its weight. The configurations of weight `0` add classes of weight `0` only. -/
noncomputable def programme (σ : Series Symbol) : Programme Symbol (Configuration Symbol) where
  clause := Configuration.out
  weight := σ

/-- The programme of the clauses of a series, Paper III's: one index for each clause, the
configurations of nonzero weight. -/
noncomputable def clauseProgramme (σ : Series Symbol) :
    Programme Symbol {E : Configuration Symbol // σ E ≠ 0} where
  clause E := Configuration.out E.1
  weight E := σ E.1

/-- The programme of a series presents it. -/
theorem programme_presents (σ : Series Symbol) : σ.programme.Presents σ := by
  funext E
  show ∑' i : {E' : Configuration Symbol // Configuration.mk (Configuration.out E') = E},
    σ i = σ E
  let i₀ : {E' : Configuration Symbol // Configuration.mk (Configuration.out E') = E} :=
    ⟨E, Configuration.mk_out E⟩
  rw [tsum_eq_single i₀ fun i hi => absurd (Subtype.ext
    ((Configuration.mk_out i.1).symm.trans i.2)) hi]

/-- The programme of the clauses of a series presents it. -/
theorem clauseProgramme_presents (σ : Series Symbol) : σ.clauseProgramme.Presents σ := by
  funext E
  show ∑' i : {i : {E : Configuration Symbol // σ E ≠ 0} //
    Configuration.mk (Configuration.out i.1) = E}, σ i.1.1 = σ E
  by_cases hE : σ E = 0
  · rw [hE]
    refine tsum_eq_zero_iff.2 fun i => ?_
    have : i.1.1 = E := (Configuration.mk_out _).symm.trans i.2
    rw [this, hE]
  · let i₀ : {i : {E : Configuration Symbol // σ E ≠ 0} //
        Configuration.mk (Configuration.out i.1) = E} := ⟨⟨E, hE⟩, Configuration.mk_out E⟩
    rw [tsum_eq_single i₀ fun i hi => absurd (Subtype.ext (Subtype.ext
      ((Configuration.mk_out _).symm.trans i.2))) hi]

variable [DecidableEq Symbol]

/-- **The execution of a series at 1** on `R` (Paper III at 964c2c6a, Definition 2.5 (LOG-005)):
`σ_R`, the execution of its programme. -/
noncomputable def execution (σ : Series Symbol) (R : Set Symbol) : Series Symbol :=
  σ.programme.execution R

end Series

end Contraction.AtOne
