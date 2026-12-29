import TranscendentalSyntaxMathlib.EquationalTheories.Permutations
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# The free theory and (A1)–(A4)

Paper II (Algebra) at main c21fa109 defines the *free theory*, of syntactic unification, as the
permutation theory with trivial groups (Section 3.6, *Separating instances*), and uses it in the
last sentence of Corollary 3.54(2) (ALG-196), whose hypotheses are (A1)–(A4). This module defines
it as the equational theory with no axioms (`EquationalTheory.free`) and proves:

* equality modulo it is syntactic (`EquationalTheory.free_eqv_iff_eq`), so its unifiers are the
  core's solutions (`EquationalTheory.free_unifies_iff`);
* it satisfies (A1)–(A4) over a signature with infinitely many constants
  (`EquationalTheory.free_conditions`). As it has no axioms, it is regular
  (`EquationalTheory.free_regular`) and every constant is fresh
  (`EquationalTheory.free_freshConstants`); as it is the permutation theory with trivial groups
  (`EquationalTheory.free_eq_permutationTheory`), ground matching is finite and equivalent
  unifiers are renamings (`EquationalTheory.free_groundMatchingFinite`,
  `EquationalTheory.free_renamingsOfEquivalent`), as Theorem 3.44 (ALG-193) proves for every
  permutation theory.
  Only (A1) needs infinitely many constants.

Uses, from the core: from `Sources/RankedTerms.lean`, `RankedTerm` with `Equation` and `Solves`.
From this package: from `Theories.lean`, `EquationalTheory` with `Eqv`, `Eqv.arg`, `Eqv.of_axiom`,
`Eqv.refl`, `Eqv.symm`, `Eqv.trans`, `Regular`, `axioms` and `respectsArity_axioms`; from
`Substitutions.lean`, in `EquationalTheory`, `FreshConstants`, `GroundMatchingFinite`,
`RenamingsOfEquivalent` and `Unifies`; from `Permutations.lean`, in `EquationalTheory`,
`permutationTheory`, `permutationTheory_groundMatchingFinite` and
`permutationTheory_renamingsOfEquivalent`.

From Mathlib, the main notions only: `Subgroup`, with its bottom element and `Subgroup.mem_bot`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm

universe u
variable {Symbol : Type u} {ar : Symbol → ℕ}

namespace EquationalTheory

variable (Symbol ar) in
/-- The *free theory* over the ranked signature with the arities `ar`: no axioms (Paper II at
main c21fa109, Corollary 3.54(2), ALG-196). -/
def free : EquationalTheory Symbol ar where
  axioms := ∅
  respectsArity_axioms := fun _ h => h.elim

/-- Equality modulo the free theory is syntactic. -/
theorem free_eqv_iff_eq {s t : RankedTerm Symbol} : (free Symbol ar).Eqv s t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ Eqv.refl _⟩
  induction h with
  | of_axiom he _ _ => exact he.elim
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | arg f pre post _ ih => rw [ih]

/-- The unifiers modulo the free theory are the core's solutions. -/
theorem free_unifies_iff {S : List (Equation Symbol)} {θ : ℕ → RankedTerm Symbol} :
    (free Symbol ar).Unifies S θ ↔ Solves S θ :=
  forall₂_congr fun _ _ => free_eqv_iff_eq

/-- The free theory is the permutation theory of any trivial groups, every permutation in every
`G f` the identity: neither has axioms. -/
theorem free_eq_permutationTheory {G : ∀ f, Subgroup (Equiv.Perm (Fin (ar f)))}
    (hG : ∀ f, ∀ π ∈ G f, π = 1) : free Symbol ar = permutationTheory G := by
  have h : (free Symbol ar).axioms = (permutationTheory G).axioms := by
    ext e
    refine ⟨fun h => h.elim, ?_⟩
    rintro ⟨f, π, hπ, h1, -⟩
    exact absurd (hG f π hπ) h1
  generalize free Symbol ar = E at h
  generalize permutationTheory G = E' at h
  cases E
  cases E'
  simp only at h
  subst h
  rfl

/-- (A2) for the free theory: it has no axioms. -/
theorem free_regular : (free Symbol ar).Regular := fun _ h => h.elim

/-- (A1) for the free theory, over a signature with infinitely many constants: no axiom contains
a constant. -/
theorem free_freshConstants (hc : {c : Symbol | ar c = 0}.Infinite) :
    (free Symbol ar).FreshConstants :=
  hc.mono fun _ hc => ⟨hc, fun _ he => he.elim⟩

/-- (A3) for the free theory, as for the permutation theory with trivial groups. -/
theorem free_groundMatchingFinite : (free Symbol ar).GroundMatchingFinite := by
  rw [free_eq_permutationTheory (G := fun _ => ⊥) fun _ _ hπ => Subgroup.mem_bot.1 hπ]
  exact permutationTheory_groundMatchingFinite _

/-- (A4) for the free theory, as for the permutation theory with trivial groups. -/
theorem free_renamingsOfEquivalent : (free Symbol ar).RenamingsOfEquivalent := by
  rw [free_eq_permutationTheory (G := fun _ => ⊥) fun _ _ hπ => Subgroup.mem_bot.1 hπ]
  exact permutationTheory_renamingsOfEquivalent _

/-- **(A1)–(A4) for the free theory** (Paper II at main c21fa109, Corollary 3.54(2), ALG-196),
over a signature with infinitely many constants. -/
theorem free_conditions (hc : {c : Symbol | ar c = 0}.Infinite) :
    (free Symbol ar).FreshConstants ∧ (free Symbol ar).Regular ∧
      (free Symbol ar).GroundMatchingFinite ∧ (free Symbol ar).RenamingsOfEquivalent :=
  ⟨free_freshConstants hc, free_regular, free_groundMatchingFinite, free_renamingsOfEquivalent⟩

end EquationalTheory

end Contraction
