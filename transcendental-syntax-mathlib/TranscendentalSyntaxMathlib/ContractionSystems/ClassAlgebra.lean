import TranscendentalSyntaxMathlib.ContractionSystems.Classes

/-!
# The configuration algebra of a linear contraction system

Paper II (Algebra) at main 1bc4e5e9, the paragraph after Lemma 3.2 (ALG-014): the *configuration
algebra* `Λ(𝕂)` of a linear contraction system (Definition 3.1, ALG-013), the vector space with
basis the classes `[C]` of configurations under transport, with the product `[C] [C'] := [C C']`
and the unit `[∅]`. In the paper the product of two configurations lies on the tagged union of
their positions; here positions lie in one fixed type `Pos`, so the product of two classes is the
class of the product of two representatives with disjoint positions, which needs `Pos` to be
infinite.

* `exists_perm_eqOn`: a map injective on a finite set agrees there with a permutation;
  `exists_perm_eqOn_eqOn`: so do two permutations on disjoint finite sets with disjoint images;
  `exists_perm_forall_notMem`: with infinitely many elements, a permutation moves a finite set off
  another finite set.
* `smul_eq_smul_of_eqOn`: a transport depends only on what the permutation does on the positions.
* `Classes`: the classes of configurations under the permutations of `Pos`, with `classOf C`, the
  class `[C]`, and `apart C G`, a transport of `G` whose positions avoid those of `C`.
* `classOf_mul_eq`: the class of a product of configurations with disjoint positions depends only
  on the classes of the factors. So, when `Pos` is infinite, the classes form a commutative monoid,
  with `classOf C * classOf D = classOf (C D)` for configurations with disjoint positions
  (`classOf_mul_classOf`) and the unit `classOf one`.
* `ClassAlgebra`: `Λ(𝕂)`, the monoid algebra of that monoid over `k`, a commutative `k`-algebra,
  whose series are those of `PowerSeries`; `toClassAlgebra`: the class map from formal
  combinations of configurations, with `toClassAlgebra_single_mul` for products.

The package declarations used are `LinearContractionSystem` with its fields `positions_smul`,
`smul_eq_self`, `positions_mul`, `positions_one`, `smul_mul`, `mul_comm_of_disjoint`,
`mul_assoc_of_disjoint` and `one_mul_eq`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`), and `Orbits`,
`toOrbits` and `toOrbits_single` (`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`).
No core declaration is used.
-/

namespace Contraction

open Finset

/-! ## Permutations through given values -/

section Perm

variable {α : Type*}

/-- A map injective on a finite set agrees there with a permutation. -/
theorem exists_perm_eqOn (s : Finset α) {f : α → α} (hf : Set.InjOn f s) :
    ∃ σ : Equiv.Perm α, ∀ p ∈ s, σ p = f p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun p hp => absurd hp (notMem_empty p)⟩
  | insert a s ha ih =>
    obtain ⟨σ, hσ⟩ := ih (hf.mono (coe_subset.2 (subset_insert a s)))
    refine ⟨Equiv.swap (f a) (σ a) * σ, fun p hp => ?_⟩
    rw [Equiv.Perm.mul_apply]
    rcases mem_insert.1 hp with rfl | hp
    · exact Equiv.swap_apply_right _ _
    · rw [hσ p hp]
      refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => ?_)
      · exact ha (hf (mem_coe.2 (mem_insert_of_mem hp)) (mem_coe.2 (mem_insert_self a s)) h ▸ hp)
      · rw [← hσ p hp] at h
        exact ha (σ.injective h ▸ hp)

/-- Two permutations, on two disjoint finite sets whose images are disjoint, agree there with one
permutation. -/
theorem exists_perm_eqOn_eqOn {s t : Finset α} (hst : Disjoint s t) (π ρ : Equiv.Perm α)
    (h : Disjoint (s.map π.toEmbedding) (t.map ρ.toEmbedding)) :
    ∃ σ : Equiv.Perm α, (∀ p ∈ s, σ p = π p) ∧ ∀ p ∈ t, σ p = ρ p := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_eqOn (s ∪ t) (f := fun p => if p ∈ s then π p else ρ p) (by
    intro p hp q hq hpq
    dsimp only at hpq
    rw [mem_coe, mem_union] at hp hq
    by_cases hps : p ∈ s <;> by_cases hqs : q ∈ s
    · rw [ite_eq_left hps, ite_eq_left hqs] at hpq
      exact π.injective hpq
    · rw [ite_eq_left hps, ite_eq_right hqs] at hpq
      exact absurd (hpq ▸ mem_map_of_mem π.toEmbedding hps)
        (disjoint_right.1 h (mem_map_of_mem ρ.toEmbedding (hq.resolve_left hqs)))
    · rw [ite_eq_right hps, ite_eq_left hqs] at hpq
      exact absurd (hpq ▸ mem_map_of_mem ρ.toEmbedding (hp.resolve_left hps))
        (disjoint_left.1 h (mem_map_of_mem π.toEmbedding hqs))
    · rw [ite_eq_right hps, ite_eq_right hqs] at hpq
      exact ρ.injective hpq)
  exact ⟨σ, fun p hp => by rw [hσ p (mem_union_left _ hp), ite_eq_left hp],
    fun p hp => by rw [hσ p (mem_union_right _ hp), ite_eq_right (disjoint_right.1 hst hp)]⟩

/-- With infinitely many elements, a permutation moves a finite set off another finite set. -/
theorem exists_perm_forall_notMem [Infinite α] (s T : Finset α) :
    ∃ σ : Equiv.Perm α, ∀ p ∈ s, σ p ∉ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun p hp => absurd hp (notMem_empty p)⟩
  | insert a s ha ih =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (insert (σ a) (T ∪ s.image σ))
    rw [mem_insert, mem_union, not_or, not_or] at hq
    refine ⟨Equiv.swap (σ a) q * σ, fun p hp => ?_⟩
    rw [Equiv.Perm.mul_apply]
    rcases mem_insert.1 hp with rfl | hp
    · rw [Equiv.swap_apply_left]
      exact hq.2.1
    · have h1 : σ p ≠ σ a := σ.injective.ne fun h : p = a => ha (h ▸ hp)
      have h2 : σ p ≠ q := fun h : σ p = q => hq.2.2 (h ▸ mem_image_of_mem σ hp)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hσ p hp

end Perm

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- A transport depends only on what the permutation does on the positions. -/
theorem smul_eq_smul_of_eqOn {π σ : Equiv.Perm Pos} {C : Conf}
    (h : ∀ p ∈ K.positions C, π p = σ p) : π • C = σ • C := by
  have h' : (σ⁻¹ * π) • C = C := K.smul_eq_self fun p hp => by
    rw [Equiv.Perm.mul_apply, h p hp]
    exact σ.symm_apply_apply p
  calc π • C = σ • (σ⁻¹ * π) • C := by rw [smul_smul, mul_inv_cancel_left]
    _ = σ • C := by rw [h']

/-! ## Classes of configurations -/

/-- The classes of configurations under transport, the isomorphism classes `[C]` of the paragraph
after Lemma 3.2 (ALG-014). -/
def Classes (_ : LinearContractionSystem k Sym Ty Pos Conf) : Type _ :=
  Orbits (Equiv.Perm Pos) Conf

/-- The class `[C]` of a configuration. -/
def classOf (C : Conf) : K.Classes := (Quotient.mk'' C : Orbits (Equiv.Perm Pos) Conf)

/-- A configuration in a class. -/
noncomputable def rep (x : K.Classes) : Conf :=
  Quotient.out (s := MulAction.orbitRel (Equiv.Perm Pos) Conf) x

@[simp] theorem classOf_rep (x : K.Classes) : K.classOf (K.rep x) = x :=
  Quotient.out_eq (s := MulAction.orbitRel (Equiv.Perm Pos) Conf) x

theorem classOf_eq_classOf_iff {C D : Conf} :
    K.classOf C = K.classOf D ↔ ∃ π : Equiv.Perm Pos, π • D = C :=
  Quotient.eq''.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

@[simp] theorem classOf_smul (π : Equiv.Perm Pos) (C : Conf) :
    K.classOf (π • C) = K.classOf C :=
  K.classOf_eq_classOf_iff.2 ⟨π, rfl⟩

/-- The class of a product of configurations with disjoint positions depends only on the classes
of the factors. -/
theorem classOf_mul_eq {C D C' D' : Conf} (h : Disjoint (K.positions C) (K.positions D))
    (h' : Disjoint (K.positions C') (K.positions D')) (hC : K.classOf C = K.classOf C')
    (hD : K.classOf D = K.classOf D') : K.classOf (K.mul C D) = K.classOf (K.mul C' D') := by
  obtain ⟨π, hπ⟩ := K.classOf_eq_classOf_iff.1 hC
  obtain ⟨ρ, hρ⟩ := K.classOf_eq_classOf_iff.1 hD
  obtain ⟨σ, hσC, hσD⟩ := exists_perm_eqOn_eqOn h' π ρ (by
    rw [← K.positions_smul, ← K.positions_smul, hπ, hρ]
    exact h)
  refine K.classOf_eq_classOf_iff.2 ⟨σ, ?_⟩
  rw [K.smul_mul, K.smul_eq_smul_of_eqOn hσC, K.smul_eq_smul_of_eqOn hσD, hπ, hρ]

variable [Infinite Pos]

/-- A transport of `G` whose positions avoid those of `C`. -/
noncomputable def apart (C G : Conf) : Conf :=
  (exists_perm_forall_notMem (K.positions G) (K.positions C)).choose • G

theorem disjoint_apart (C G : Conf) : Disjoint (K.positions C) (K.positions (K.apart C G)) := by
  rw [apart, K.positions_smul, disjoint_right]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
  exact (exists_perm_forall_notMem (K.positions G) (K.positions C)).choose_spec q hq

@[simp] theorem classOf_apart (C G : Conf) : K.classOf (K.apart C G) = K.classOf G :=
  K.classOf_smul _ G

/-- Every class has a configuration whose positions avoid those of a given configuration. -/
theorem exists_classOf_eq (C : Conf) (x : K.Classes) :
    ∃ D, Disjoint (K.positions C) (K.positions D) ∧ K.classOf D = x :=
  ⟨K.apart C (K.rep x), K.disjoint_apart _ _, by rw [classOf_apart, classOf_rep]⟩

/-- The product of classes: the class of the product of representatives with disjoint
positions. -/
noncomputable def classMul (x y : K.Classes) : K.Classes :=
  K.classOf (K.mul (K.rep x) (K.apart (K.rep x) (K.rep y)))

theorem classMul_classOf {C D : Conf} (h : Disjoint (K.positions C) (K.positions D)) :
    K.classMul (K.classOf C) (K.classOf D) = K.classOf (K.mul C D) :=
  K.classOf_mul_eq (K.disjoint_apart _ _) h (by rw [classOf_rep])
    (by rw [classOf_apart, classOf_rep])

/-- The classes form a commutative monoid, with the product of representatives with disjoint
positions and the unit `[∅]` (the paragraph after Lemma 3.2, ALG-014). -/
noncomputable instance : CommMonoid K.Classes where
  mul := K.classMul
  one := K.classOf K.one
  mul_assoc x y z := by
    show K.classMul (K.classMul x y) z = K.classMul x (K.classMul y z)
    obtain ⟨C, rfl⟩ : ∃ C, K.classOf C = x := ⟨K.rep x, K.classOf_rep x⟩
    obtain ⟨D, hCD, rfl⟩ := K.exists_classOf_eq C y
    obtain ⟨E, hE, rfl⟩ := K.exists_classOf_eq (K.mul C D) z
    have hCDE := hE
    rw [K.positions_mul hCD, disjoint_union_left] at hE
    have hCDE' : Disjoint (K.positions C) (K.positions (K.mul D E)) := by
      rw [K.positions_mul hE.2]
      exact disjoint_union_right.2 ⟨hCD, hE.1⟩
    rw [K.classMul_classOf hCD, K.classMul_classOf hCDE, K.classMul_classOf hE.2,
      K.classMul_classOf hCDE', K.mul_assoc_of_disjoint hCD hE.1 hE.2]
  one_mul x := by
    show K.classMul (K.classOf K.one) x = x
    obtain ⟨C, hC, rfl⟩ := K.exists_classOf_eq K.one x
    rw [K.classMul_classOf hC, K.one_mul_eq]
  mul_one x := by
    show K.classMul x (K.classOf K.one) = x
    obtain ⟨C, rfl⟩ : ∃ C, K.classOf C = x := ⟨K.rep x, K.classOf_rep x⟩
    have h : Disjoint (K.positions C) (K.positions K.one) := by
      rw [K.positions_one]
      exact disjoint_empty_right _
    rw [K.classMul_classOf h, K.mul_comm_of_disjoint h, K.one_mul_eq]
  mul_comm x y := by
    show K.classMul x y = K.classMul y x
    obtain ⟨C, rfl⟩ : ∃ C, K.classOf C = x := ⟨K.rep x, K.classOf_rep x⟩
    obtain ⟨D, hCD, rfl⟩ := K.exists_classOf_eq C y
    rw [K.classMul_classOf hCD, K.classMul_classOf hCD.symm, K.mul_comm_of_disjoint hCD]

/-- `[C] [D] = [C D]` for configurations with disjoint positions. -/
theorem classOf_mul_classOf {C D : Conf} (h : Disjoint (K.positions C) (K.positions D)) :
    K.classOf C * K.classOf D = K.classOf (K.mul C D) :=
  K.classMul_classOf h

theorem classOf_one : K.classOf K.one = 1 := rfl

/-! ## The configuration algebra -/

/-- **The configuration algebra** `Λ(𝕂)` (the paragraph after Lemma 3.2, ALG-014): the formal
combinations of classes of configurations, with the product of classes, a commutative
`k`-algebra. -/
abbrev ClassAlgebra : Type _ := MonoidAlgebra k K.Classes

/-- The class map from formal combinations of configurations to `Λ(𝕂)`. -/
noncomputable def toClassAlgebra : (Conf →₀ k) →ₗ[k] K.ClassAlgebra :=
  (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    (toOrbits (G := Equiv.Perm Pos) : (Conf →₀ k) →ₗ[k] (K.Classes →₀ k))

omit [Infinite Pos] in
theorem toClassAlgebra_single (C : Conf) (a : k) :
    K.toClassAlgebra (Finsupp.single C a) = MonoidAlgebra.single (K.classOf C) a := by
  change MonoidAlgebra.ofCoeff (M := K.Classes)
    (toOrbits (G := Equiv.Perm Pos) (Finsupp.single C a)) = _
  rw [toOrbits_single]
  rfl

/-- The class map sends the product of two configurations with disjoint positions to the product
of their classes. -/
theorem toClassAlgebra_single_mul {C D : Conf} (h : Disjoint (K.positions C) (K.positions D)) :
    K.toClassAlgebra (Finsupp.single (K.mul C D) 1) =
      K.toClassAlgebra (Finsupp.single C 1) * K.toClassAlgebra (Finsupp.single D 1) := by
  rw [toClassAlgebra_single, toClassAlgebra_single, toClassAlgebra_single,
    MonoidAlgebra.single_mul_single, K.classOf_mul_classOf h, one_mul]

end LinearContractionSystem

end Contraction
