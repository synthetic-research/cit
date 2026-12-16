import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.RingTheory.Ideal.Defs
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Configuration

/-!
# The configuration algebra

The contraction paper at a38b294d, Section 3: Definition 3.1 (the configuration algebra),
Definition 3.4 (the closure projection), Proposition 3.5 (closure is a homomorphism) and
Definition 3.6 (the augmentation).

* The *configuration algebra* `ConfigurationAlgebra k Symbol` is the monoid algebra of the
  commutative monoid of configurations over a field `k`: the vector space with basis the
  configurations, the product of configurations extended bilinearly, and unit `[ ]`.
* A configuration is *`A`-free* (`Configuration.Free`) when none of its literals has its symbol in
  `A`. The *`A`-free subalgebra* (`freeSubalgebra`) is spanned by the `A`-free configurations,
  and the *ideal of `A`* (`freeIdeal`) by the others; the two are complementary
  (`isCompl_free_ideal`).
* The *closure projection* `closure A` sends an `A`-free configuration to itself and the others to
  `0`. **Proposition 3.5**: it is an algebra homomorphism (by construction), idempotent
  (`closure_idem`), onto the `A`-free subalgebra (`closure_mem_free`, `closure_eq_self_iff`) along
  the ideal (`closure_eq_zero_iff`), and `closure A ∘ closure B = closure (A ∪ B)`
  (`closure_comp_closure`).
* The *augmentation* (`augmentation`) is the algebra homomorphism to `k` that sends every
  configuration to `1`.

The paper takes `k` of characteristic `0`; nothing here needs it.
-/

namespace Contraction

open TranscendentalSyntax

universe u

variable {Symbol : Type u}

/-! ## Literals on a set of symbols -/

/-- An item is a *literal on `A`* when it is a literal whose symbol is in `A`. -/
def IsLiteralOn (A : Set Symbol) : Item Symbol → Prop
  | .term _ => False
  | .literal a => a.symbol ∈ A

/-- A substitution keeps literals and their symbols. -/
@[simp] theorem isLiteralOn_subst {A : Set Symbol} (θ : ℕ → Term Symbol) (e : Item Symbol) :
    IsLiteralOn A (e.subst θ) ↔ IsLiteralOn A e := by
  cases e <;> rfl

@[simp] theorem isLiteralOn_rename {A : Set Symbol} (f : ℕ → ℕ) (e : Item Symbol) :
    IsLiteralOn A (e.rename f) ↔ IsLiteralOn A e :=
  isLiteralOn_subst _ e

theorem isLiteralOn_union {A B : Set Symbol} {e : Item Symbol} :
    IsLiteralOn (A ∪ B) e ↔ IsLiteralOn A e ∨ IsLiteralOn B e := by
  cases e <;> simp [IsLiteralOn]

/-- A list is `A`-free when none of its literals has its symbol in `A`. -/
def ListFree (A : Set Symbol) (L : List (Item Symbol)) : Prop := ∀ e ∈ L, ¬ IsLiteralOn A e

theorem listFree_of_variant {A : Set Symbol} {L L' : List (Item Symbol)} (h : Variant L L')
    (hL : ListFree A L) : ListFree A L' := by
  obtain ⟨σ, hσ⟩ := h
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 (hσ.symm.subset he)
  rw [isLiteralOn_rename]
  exact hL e₀ he₀

namespace Configuration

/-- A configuration is *`A`-free* when none of its literals has its symbol in `A`
(Definition 3.4). -/
def Free (A : Set Symbol) (C : Configuration Symbol) : Prop :=
  Quotient.liftOn C (ListFree A) fun _ _ h =>
    propext ⟨listFree_of_variant h, listFree_of_variant (Variant.symm h)⟩

@[simp] theorem free_mk {A : Set Symbol} {L : List (Item Symbol)} :
    Free A (mk L) ↔ ListFree A L :=
  Iff.rfl

theorem free_one (A : Set Symbol) : Free A (1 : Configuration Symbol) := by
  rw [one_def, free_mk]
  intro e he
  simp at he

/-- A product is `A`-free exactly when both factors are. -/
theorem free_mul {A : Set Symbol} {C D : Configuration Symbol} :
    Free A (C * D) ↔ Free A C ∧ Free A D := by
  induction C using ind with | h L => ?_
  induction D using ind with | h L' => ?_
  obtain ⟨L'', hL'', hap⟩ := exists_apart L' L
  rw [← hL'', mk_mul_mk_of_apart hap, free_mk, free_mk, free_mk]
  simp only [ListFree, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem free_union {A B : Set Symbol} {C : Configuration Symbol} :
    Free (A ∪ B) C ↔ Free A C ∧ Free B C := by
  induction C using ind with | h L => ?_
  simp only [free_mk, ListFree, isLiteralOn_union, not_or]
  exact ⟨fun h => ⟨fun e he => (h e he).1, fun e he => (h e he).2⟩,
    fun h e he => ⟨h.1 e he, h.2 e he⟩⟩

theorem free_ofFamily {A : Set Symbol} {ι : Type*} [Fintype ι] {e : ι → Item Symbol} :
    Free A (ofFamily e) ↔ ∀ i, ¬ IsLiteralOn A (e i) := by
  obtain ⟨n, e', he'⟩ := exists_ofFamily (ofFamily e)
  have key : ∀ {κ : Type _} [Fintype κ] (f : κ → Item Symbol) (L : List (Item Symbol)),
      ofFamily f = mk L → (Free A (mk L) ↔ ∀ i, ¬ IsLiteralOn A (f i)) := by
    intro κ _ f L hfL
    rw [← ofFamily_fin L] at hfL
    obtain ⟨β, σ, h⟩ := ofFamily_eq_ofFamily_iff.1 hfL
    rw [free_mk]
    constructor
    · intro hL i
      have := hL _ (List.get_mem L (β i))
      rwa [h i, isLiteralOn_rename] at this
    · intro hf e he
      obtain ⟨j, rfl⟩ := List.get_of_mem he
      obtain ⟨i, rfl⟩ := β.surjective j
      rw [h i, isLiteralOn_rename]
      exact hf i
  induction h : ofFamily e using ind with | h L => exact key e L h

end Configuration

/-! ## The configuration algebra -/

/-- The *configuration algebra* (Definition 3.1): the vector space over `k` with basis the
configurations, the product of configurations extended bilinearly, and unit `[ ]`. -/
abbrev ConfigurationAlgebra (k : Type*) [Field k] (Symbol : Type u) :=
  MonoidAlgebra k (Configuration Symbol)

variable (k : Type*) [Field k]

open MonoidAlgebra

/-- The closure projection on configurations: an `A`-free configuration is kept, the others
are sent to `0`. It is a monoid homomorphism, since a product is `A`-free exactly when both
factors are. -/
noncomputable def closureHom (A : Set Symbol) :
    Configuration Symbol →* ConfigurationAlgebra k Symbol where
  toFun C := by classical exact if C.Free A then single C 1 else 0
  map_one' := by
    simp only [Configuration.free_one, ↓reduceIte]
    rfl
  map_mul' C D := by
    classical
    by_cases hC : C.Free A <;> by_cases hD : D.Free A <;>
      simp [hC, hD, Configuration.free_mul, single_mul_single]

/-- The *closure projection* `π_A` (Definition 3.4), as an algebra homomorphism: it keeps the
`A`-free configurations and sends the others to `0`. -/
noncomputable def closure (A : Set Symbol) :
    ConfigurationAlgebra k Symbol →ₐ[k] ConfigurationAlgebra k Symbol :=
  lift k (ConfigurationAlgebra k Symbol) (Configuration Symbol) (closureHom k A)

variable {k}

open scoped Classical in
theorem closure_single (A : Set Symbol) (C : Configuration Symbol) (c : k) :
    closure k A (single C c) = if C.Free A then single C c else 0 := by
  classical
  rw [closure, lift_single]
  change c • (if C.Free A then single C 1 else 0) = _
  split_ifs <;> simp

theorem closure_single_of_free {A : Set Symbol} {C : Configuration Symbol} (h : C.Free A) (c : k) :
    closure k A (single C c) = single C c := by
  simp [closure_single, h]

theorem closure_single_of_not_free {A : Set Symbol} {C : Configuration Symbol} (h : ¬ C.Free A)
    (c : k) : closure k A (single C c) = 0 := by
  simp [closure_single, h]

/-- Two algebra homomorphisms out of the configuration algebra agree when they agree on
configurations. -/
theorem algHom_ext_configuration {B : Type*} [Semiring B] [Algebra k B]
    {φ ψ : ConfigurationAlgebra k Symbol →ₐ[k] B} (h : ∀ C, φ (single C 1) = ψ (single C 1)) :
    φ = ψ :=
  algHom_ext h (Subsingleton.elim _ _)

/-- **Proposition 3.5**: the closure projection is idempotent. -/
theorem closure_idem (A : Set Symbol) :
    (closure k A).comp (closure k A) = closure k (Symbol := Symbol) A := by
  refine algHom_ext_configuration fun C => ?_
  by_cases h : C.Free A
  · simp [closure_single_of_free h]
  · simp [closure_single_of_not_free h]

/-- **Proposition 3.5**: `π_A π_B = π_{A ∪ B}`. -/
theorem closure_comp_closure (A B : Set Symbol) :
    (closure k A).comp (closure k B) = closure k (Symbol := Symbol) (A ∪ B) := by
  refine algHom_ext_configuration fun C => ?_
  by_cases hB : C.Free B
  · by_cases hA : C.Free A
    · simp [closure_single_of_free hB, closure_single_of_free hA,
        closure_single_of_free (Configuration.free_union.2 ⟨hA, hB⟩)]
    · simp [closure_single_of_free hB, closure_single_of_not_free hA,
        closure_single_of_not_free fun h => hA (Configuration.free_union.1 h).1]
  · simp [closure_single_of_not_free hB,
      closure_single_of_not_free fun h => hB (Configuration.free_union.1 h).2]

/-! ## The `A`-free subalgebra and the ideal of `A` -/

variable (k) in
/-- The span of the `A`-free configurations. -/
noncomputable def freeSubmodule (A : Set Symbol) : Submodule k (ConfigurationAlgebra k Symbol) :=
  Submodule.span k ((fun C => single C 1) '' {C | Configuration.Free A C})

variable (k) in
/-- The span of the configurations that are not `A`-free. -/
noncomputable def idealSubmodule (A : Set Symbol) : Submodule k (ConfigurationAlgebra k Symbol) :=
  Submodule.span k ((fun C => single C 1) '' {C | ¬ Configuration.Free A C})

/-- The closure projection lands in the `A`-free span. -/
theorem closure_mem_free (A : Set Symbol) (x : ConfigurationAlgebra k Symbol) :
    closure k A x ∈ freeSubmodule k A := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single C c =>
    by_cases h : C.Free A
    · rw [closure_single_of_free h, ← mul_one c, ← smul_single']
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨C, h, rfl⟩)
    · rw [closure_single_of_not_free h]
      exact Submodule.zero_mem _

/-- What the closure projection does not keep lies in the span of the other configurations. -/
theorem sub_closure_mem_ideal (A : Set Symbol) (x : ConfigurationAlgebra k Symbol) :
    x - closure k A x ∈ idealSubmodule k A := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | single C c =>
    by_cases h : C.Free A
    · rw [closure_single_of_free h, sub_self]
      exact Submodule.zero_mem _
    · rw [closure_single_of_not_free h, sub_zero, ← mul_one c, ← smul_single']
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨C, h, rfl⟩)

/-- **Proposition 3.5**: the closure projection fixes exactly the `A`-free span. -/
theorem closure_eq_self_iff {A : Set Symbol} {x : ConfigurationAlgebra k Symbol} :
    closure k A x = x ↔ x ∈ freeSubmodule k A := by
  constructor
  · intro h
    rw [← h]
    exact closure_mem_free A x
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨C, hC, rfl⟩ := hy
      exact closure_single_of_free hC 1
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz]
    | smul c y _ hy => rw [map_smul, hy]

/-- **Proposition 3.5**: the closure projection vanishes exactly on the span of the other
configurations. -/
theorem closure_eq_zero_iff {A : Set Symbol} {x : ConfigurationAlgebra k Symbol} :
    closure k A x = 0 ↔ x ∈ idealSubmodule k A := by
  constructor
  · intro h
    simpa [h] using sub_closure_mem_ideal A x
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨C, hC, rfl⟩ := hy
      exact closure_single_of_not_free hC 1
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]

variable (k) in
/-- **Proposition 3.5**: the `A`-free subalgebra, spanned by the `A`-free configurations. -/
noncomputable def freeSubalgebra (A : Set Symbol) : Subalgebra k (ConfigurationAlgebra k Symbol) :=
  (freeSubmodule k A).toSubalgebra
    (closure_eq_self_iff.1 (map_one (closure k A)))
    (fun x y hx hy => closure_eq_self_iff.1 (by
      rw [map_mul, closure_eq_self_iff.2 hx, closure_eq_self_iff.2 hy]))

variable (k) in
/-- **Proposition 3.5**: the ideal of `A`, spanned by the configurations that are not
`A`-free. -/
noncomputable def freeIdeal (A : Set Symbol) : Ideal (ConfigurationAlgebra k Symbol) where
  carrier := idealSubmodule k A
  add_mem' hx hy := Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  smul_mem' c x hx := closure_eq_zero_iff.1 (by
    rw [smul_eq_mul, map_mul, closure_eq_zero_iff.2 hx, mul_zero])

theorem mem_freeSubalgebra {A : Set Symbol} {x : ConfigurationAlgebra k Symbol} :
    x ∈ freeSubalgebra k A ↔ closure k A x = x :=
  closure_eq_self_iff.symm

theorem mem_freeIdeal {A : Set Symbol} {x : ConfigurationAlgebra k Symbol} :
    x ∈ freeIdeal k A ↔ closure k A x = 0 :=
  closure_eq_zero_iff.symm

/-- **Proposition 3.5**: the configuration algebra is the direct sum of the `A`-free span and the
span of the other configurations. -/
theorem isCompl_free_ideal (A : Set Symbol) :
    IsCompl (freeSubmodule k A) (idealSubmodule k (Symbol := Symbol) A) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [← closure_eq_self_iff.2 hx, closure_eq_zero_iff.2 hx']
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have := Submodule.add_mem_sup (closure_mem_free A x) (sub_closure_mem_ideal A x)
    rwa [add_sub_cancel] at this

/-! ## The augmentation -/

/-- The *augmentation* (Definition 3.6): the linear map that sends every configuration to `1`.
It is an algebra homomorphism, since `ε(C D) = 1 = ε(C) ε(D)`. -/
noncomputable def augmentation (k : Type*) [Field k] (Symbol : Type u) :
    ConfigurationAlgebra k Symbol →ₐ[k] k :=
  lift k k (Configuration Symbol) 1

@[simp] theorem augmentation_single (C : Configuration Symbol) (c : k) :
    augmentation k Symbol (single C c) = c := by
  simp [augmentation]

end Contraction
