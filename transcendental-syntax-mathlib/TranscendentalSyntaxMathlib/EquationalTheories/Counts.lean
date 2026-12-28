import TranscendentalSyntaxMathlib.EquationalTheories.Substitutions
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counts of factorisations and their combinations

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*) and Appendix A, on a
finite set `V` of variables:

* a *factorisation* of a ground substitution `η` on `V` through a substitution `θ` is a ground
  substitution `γ` of the new variables of `θ`, with values modulo `E`, such that `θγ =_E η` on
  `V` (`EquationalTheory.Factorises`), and `χ_θ(η)` is their number (`EquationalTheory.chi`),
  a natural number, `0` when there are infinitely many. Under (A3) there are finitely many
  (`finite_factorisations`);
* renamings have the same counts under (A2) (`chi_eq_of_renaming`), so the counts of a renaming
  class are those of any of its members, read here on a chosen one, `Quot.out`
  (`chi_out`);
* for a finite combination `R` of substitutions on `V` up to renaming, with coefficients in `K`,
  `χ_R = Σ R(θ) χ_θ` (`EquationalTheory.chiComb`), a linear map;
* property (F) of Definition 3.41 (ALG-191) (`EquationalTheory.PropertyF`) and
  count-faithfulness, from the paragraph before Theorem 3.46
  (`EquationalTheory.CountFaithful`).

Lemma A.10 (ALG-197, *Cone counts are independent*) is `EquationalTheory.countFaithful`: a
theory with (A1), (A3) and (A4) is count-faithful over every field of characteristic `0`. The
proof is the paper's: a class whose representative is an instance of no other one
(`exists_mem_forall_imp_of_trans`), and fresh constants for its new variables
(`exists_freshConstants`), replaced back by variables with `eqv_replace`
(`isInstance_of_eqv_subst_constants`); Corollary 3.54(1) uses the same two lemmas. Lemma A.11
(ALG-198, *Composition*) is `newVars_andThen` and `chi_andThen`, under (A3). Neither uses (A2):
the counts of a class are read on the representative `Quot.out`, and the new variables are those
of the chosen values. Under (A2) the new variables do not depend on the values modulo `E`
(`EquationalTheory.Eqv.vars_eq`) and every member of a class has the counts of its representative
(`chi_out`).

Uses, from the core (`Sources/RankedTerms.lean`): `RankedTerm` with `var` and `app`, `subst`
with `subst_var`, and `RespectsArity` with `respectsArity_subst`. From this package: from
`Terms.lean`, `vars`, `mem_vars_subst`, `symbols` with `finite_symbols`, `subst_subst`,
`subst_congr`, `subst_var_self`, `respectsArity_app_iff`, and `replace` with
`replace_app_of_eq_some`, `replace_subst` and `respectsArity_replace`; from `Theories.lean`,
`EquationalTheory` with `axioms`, `Regular`, `Eqv` with `Eqv.symm` and `Eqv.trans`, `eqv_subst`,
`eqv_subst_of_vars` and `eqv_replace`; from `Substitutions.lean`, `RankedSubst` with
`respectsArity`, `andThen`, `andThen_apply`, `newVars`, `mem_newVars` and `vars_subset_newVars`,
and, in `EquationalTheory`, `Ground` with `groundMk`, `rep` with `rep_of_mem`, `rep_of_not_mem`,
`vars_rep`, `vars_subst_rep` and `eqv_rep_iff`, `Unifies`, `Sol`, `IsInstance` with
`IsInstance.trans`, `Renaming`, `RenamingClass`, `newVars_eq_image`, `FreshConstants`,
`GroundMatchingFinite` and `RenamingsOfEquivalent`.

From Mathlib, the main notions only: `Nat.card` with `Nat.card_congr`, `Nat.card_pos_iff` and
`Nat.card_sigma`, `finsum`, `Finsupp.linearCombination`, `Set.Infinite.natEmbedding` and
`Equiv.ofBijective`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm
open RankedSubst (newVars mem_newVars vars_subset_newVars)

universe u
variable {Symbol : Type u} {ar : Symbol → ℕ}

/-- In a nonempty finite set, a transitive relation `r` has an element `i` such that every `j`
of the set with `r i j` has `r j i`. -/
theorem exists_mem_forall_imp_of_trans {α : Type*} {r : α → α → Prop}
    (htr : ∀ a b c, r a b → r b c → r a c) {s : Finset α} (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, r i j → r j i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, fun j hj h => ?_⟩
    obtain rfl := Finset.mem_singleton.1 hj
    exact h
  | cons a s ha hs ih =>
    obtain ⟨i, hi, hmin⟩ := ih
    by_cases hia : r i a ∧ ¬ r a i
    · refine ⟨a, Finset.mem_cons_self a s, fun j hj haj => ?_⟩
      rcases Finset.mem_cons.1 hj with rfl | hj
      · exact haj
      · exact htr _ _ _ (hmin j hj (htr _ _ _ hia.1 haj)) hia.1
    · refine ⟨i, Finset.mem_cons_of_mem hi, fun j hj hij => ?_⟩
      rcases Finset.mem_cons.1 hj with rfl | hj
      · by_contra h
        exact hia ⟨hij, h⟩
      · exact hmin j hj hij

namespace EquationalTheory

variable (E : EquationalTheory Symbol ar)

/-- `γ` is a factorisation of `η` through `θ` on `V`: a ground substitution of the new variables
of `θ`, with values modulo `E`, such that `θγ =_E η` on `V`. -/
def Factorises (V : Finset ℕ) (θ : RankedSubst ar) (η : V → E.Ground)
    (γ : newVars V θ → E.Ground) : Prop :=
  ∀ x ∈ V, E.Eqv (subst (E.rep γ) (θ x)) (E.rep η x)

/-- `χ_θ(η)`: the number of factorisations of `η` through `θ` on `V`, `0` when there are
infinitely many; (A3) excludes that (`finite_factorisations`). -/
noncomputable def chi (V : Finset ℕ) (θ : RankedSubst ar) (η : V → E.Ground) : ℕ :=
  Nat.card {γ : newVars V θ → E.Ground // E.Factorises V θ η γ}

/-- `χ_R` for a finite combination `R` of substitutions on `V` up to renaming, with coefficients
in `K`: the sum of the counts of the classes, with the coefficients of `R`. The counts of a class
are read on its representative `Quot.out`; under (A2) every member has them (`chi_out`). -/
noncomputable def chiComb (K : Type*) [Semiring K] (V : Finset ℕ) :
    (E.RenamingClass V →₀ K) →ₗ[K] (V → E.Ground) → K :=
  Finsupp.linearCombination K fun c η => (E.chi V (Quot.out c) η : K)

/-- Property (F) of Definition 3.41 (ALG-191), with coefficients in `K`: for every equation
`s ≐ t` between ranked terms and every finite set `V` of variables that holds theirs, the
indicator function of `Sol^V(s ≐ t)` is `χ_R` for a finite combination `R` of unifiers of
`s ≐ t` on `V`, up to renaming. -/
def PropertyF (K : Type*) [Semiring K] : Prop :=
  ∀ s t : RankedTerm Symbol, RespectsArity ar s → RespectsArity ar t →
    ∀ V : Finset ℕ, vars s ⊆ V → vars t ⊆ V →
      ∃ R : E.RenamingClass V →₀ K,
        (∀ c ∈ R.support, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧ E.Unifies [(s, t)] θ) ∧
        ∀ η, E.chiComb K V R η = (E.Sol V [(s, t)]).indicator 1 η

/-- Count-faithfulness (Paper II (Algebra) at main c21fa109, the paragraph before Theorem 3.46),
with coefficients in `K`: for every finite set `V` of variables, the only finite combination `R`
of substitutions on `V`, up to renaming, with `χ_R(η) = 0` for every ground substitution `η` on
`V` is `R = 0`. -/
def CountFaithful (K : Type*) [Semiring K] : Prop :=
  ∀ (V : Finset ℕ) (R : E.RenamingClass V →₀ K), (∀ η, E.chiComb K V R η = 0) → R = 0

variable {E}

/-! ## Representatives -/

/-- Two ground substitutions with the same values on the same variables have the same
representatives. -/
theorem rep_eq_rep {N N' : Finset ℕ} (γ : N → E.Ground) (γ' : N' → E.Ground)
    (hN : ∀ z, z ∈ N ↔ z ∈ N') (h : ∀ z (hz : z ∈ N), γ ⟨z, hz⟩ = γ' ⟨z, (hN z).1 hz⟩) :
    ⇑(E.rep γ) = ⇑(E.rep γ') := by
  funext z
  by_cases hz : z ∈ N
  · rw [rep_of_mem γ hz, rep_of_mem γ' ((hN z).1 hz), h z hz]
  · rw [rep_of_not_mem γ hz, rep_of_not_mem γ' fun h' => hz ((hN z).2 h')]

/-! ## Counts -/

/-- (A3) makes the factorisations of `η` through `θ` finitely many. -/
theorem finite_factorisations (h3 : E.GroundMatchingFinite) (V : Finset ℕ) (θ : RankedSubst ar)
    (η : V → E.Ground) : Finite {γ : newVars V θ → E.Ground // E.Factorises V θ η γ} := by
  let e := V.equivFin
  let t : Fin V.card → RankedTerm Symbol := fun i => θ (e.symm i)
  let g : Fin V.card → RankedTerm Symbol := fun i => E.rep η (e.symm i)
  have hB : (Finset.univ.biUnion fun i => vars (t i)) = newVars V θ := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_newVars, t]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, (e.symm i).2, hi⟩
    · rintro ⟨x, hx, hz⟩
      exact ⟨e ⟨x, hx⟩, by simpa using hz⟩
  have key : ∀ A : Finset ℕ, (Finset.univ.biUnion fun i => vars (t i)) = A →
      Finite {γ : A → E.Ground // ∀ i, E.Eqv (subst (E.rep γ) (t i)) (g i)} := by
    rintro A rfl
    exact h3 V.card t g (fun i => θ.respectsArity _)
      fun i => ⟨(E.rep η).respectsArity _, vars_rep η (e.symm i).2⟩
  have := key _ hB
  exact Finite.of_injective
    (β := {γ : newVars V θ → E.Ground // ∀ i, E.Eqv (subst (E.rep γ) (t i)) (g i)})
    (fun γ => ⟨γ.1, fun i => γ.2 _ (e.symm i).2⟩)
    fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)

/-- Under (A3), a factorisation makes the count positive. -/
theorem chi_pos (h3 : E.GroundMatchingFinite) {V : Finset ℕ} {θ : RankedSubst ar}
    {η : V → E.Ground} (γ : newVars V θ → E.Ground) (hγ : E.Factorises V θ η γ) :
    0 < E.chi V θ η :=
  Nat.card_pos_iff.2 ⟨⟨⟨γ, hγ⟩⟩, finite_factorisations h3 V θ η⟩

/-- A nonzero count has a factorisation. -/
theorem exists_factorises_of_chi_ne_zero {V : Finset ℕ} {θ : RankedSubst ar} {η : V → E.Ground}
    (h : E.chi V θ η ≠ 0) : ∃ γ, E.Factorises V θ η γ := by
  obtain ⟨⟨γ, hγ⟩⟩ := (Nat.card_ne_zero.1 h).1
  exact ⟨γ, hγ⟩

/-- Without factorisations the count is `0`. -/
theorem chi_eq_zero {V : Finset ℕ} {θ : RankedSubst ar} {η : V → E.Ground}
    (h : ∀ γ, ¬ E.Factorises V θ η γ) : E.chi V θ η = 0 := by
  have : IsEmpty {γ : newVars V θ → E.Ground // E.Factorises V θ η γ} := ⟨fun γ => h γ.1 γ.2⟩
  exact Nat.card_of_isEmpty

/-- Factorisations through a renaming `θ' =_E θπ` and through `θ` correspond by `π`. -/
theorem factorises_iff_of_renaming {V : Finset ℕ} {θ θ' : RankedSubst ar} {π : ℕ → ℕ}
    (hθ' : ∀ x ∈ V, E.Eqv (θ' x) (subst (fun z => .var (π z)) (θ x)))
    (hmap : ∀ z ∈ newVars V θ, π z ∈ newVars V θ') (η : V → E.Ground)
    (γ' : newVars V θ' → E.Ground) (γ : newVars V θ → E.Ground)
    (hγ : ∀ z (hz : z ∈ newVars V θ), γ ⟨z, hz⟩ = γ' ⟨π z, hmap z hz⟩) :
    E.Factorises V θ η γ ↔ E.Factorises V θ' η γ' := by
  have key : ∀ x ∈ V, E.Eqv (subst (E.rep γ) (θ x)) (subst (E.rep γ') (θ' x)) := by
    intro x hx
    have h1 := eqv_subst (hθ' x hx) (E.rep γ').respectsArity
    simp only [subst_subst, subst_var] at h1
    have h2 : subst (E.rep γ) (θ x) = subst (fun z => E.rep γ' (π z)) (θ x) := by
      refine subst_congr fun z hz => ?_
      have hzN := vars_subset_newVars hx hz
      rw [rep_of_mem γ hzN, rep_of_mem γ' (hmap z hzN), hγ z hzN]
    rw [h2]
    exact h1.symm
  constructor
  · intro h x hx
    exact (key x hx).symm.trans (h x hx)
  · intro h x hx
    exact (key x hx).trans (h x hx)

/-- Under (A2), renamings have the same counts. -/
theorem chi_eq_of_renaming (hE : E.Regular) {V : Finset ℕ} {θ θ' : RankedSubst ar}
    (h : E.Renaming V θ θ') (η : V → E.Ground) : E.chi V θ' η = E.chi V θ η := by
  obtain ⟨π, hπ, hθ'⟩ := h
  have himg := newVars_eq_image hE hθ'
  have hmap : ∀ z ∈ newVars V θ, π z ∈ newVars V θ' := fun z hz => by
    rw [himg]
    exact Finset.mem_image_of_mem π hz
  let e : newVars V θ ≃ newVars V θ' :=
    Equiv.ofBijective (fun z => ⟨π z, hmap z z.2⟩)
      ⟨fun a b hab => Subtype.ext (hπ a.2 b.2 (Subtype.mk.inj hab)), fun w => by
        have hw : (w : ℕ) ∈ Finset.image π (newVars V θ) := by
          rw [← himg]
          exact w.2
        obtain ⟨z, hz, hzw⟩ := Finset.mem_image.1 hw
        exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩⟩
  have he : ∀ z (hz : z ∈ newVars V θ), e.symm ⟨π z, hmap z hz⟩ = ⟨z, hz⟩ :=
    fun z hz => e.symm_apply_eq.2 rfl
  unfold chi
  exact Nat.card_congr
    { toFun := fun γ' => ⟨fun z => γ'.1 (e z),
        (factorises_iff_of_renaming hθ' hmap η γ'.1 (fun z => γ'.1 (e z))
          fun _ _ => rfl).2 γ'.2⟩
      invFun := fun γ => ⟨fun w => γ.1 (e.symm w),
        (factorises_iff_of_renaming hθ' hmap η (fun w => γ.1 (e.symm w)) γ.1
          fun z hz => by rw [he z hz]).1 γ.2⟩
      left_inv := fun γ' => Subtype.ext (funext fun w => by simp)
      right_inv := fun γ => Subtype.ext (funext fun z => by simp) }

/-- Under (A2), substitutions related by the equivalence generated by renaming have the same
counts. -/
theorem chi_eq_of_eqvGen (hE : E.Regular) {V : Finset ℕ} {θ θ' : RankedSubst ar}
    (h : Relation.EqvGen (E.Renaming V) θ θ') (η : V → E.Ground) :
    E.chi V θ η = E.chi V θ' η := by
  induction h with
  | rel a b hab => exact (chi_eq_of_renaming hE hab η).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Under (A2), the representative of the class of `θ` has the counts of `θ`. -/
theorem chi_out (hE : E.Regular) {V : Finset ℕ} (θ : RankedSubst ar) (η : V → E.Ground) :
    E.chi V (Quot.out (Quot.mk (E.Renaming V) θ : E.RenamingClass V)) η = E.chi V θ η :=
  chi_eq_of_eqvGen hE (Quot.eqvGen_exact (Quot.out_eq _)) η

/-! ## Combinations -/

/-- `χ_R(η)` as a sum over the classes of `R`. -/
theorem chiComb_apply (K : Type*) [Semiring K] (V : Finset ℕ) (R : E.RenamingClass V →₀ K)
    (η : V → E.Ground) :
    E.chiComb K V R η = ∑ c ∈ R.support, R c * (E.chi V (Quot.out c) η : K) := by
  simp only [chiComb, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- `χ` of a single class. -/
theorem chiComb_single (K : Type*) [Semiring K] (V : Finset ℕ) (c : E.RenamingClass V) (a : K)
    (η : V → E.Ground) :
    E.chiComb K V (Finsupp.single c a) η = a * (E.chi V (Quot.out c) η : K) := by
  simp only [chiComb, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul]

/-- `χ` of a combination whose classes are mapped by `f`. -/
theorem chiComb_mapDomain (K : Type*) [Semiring K] {V V' : Finset ℕ}
    (f : E.RenamingClass V' → E.RenamingClass V) (R : E.RenamingClass V' →₀ K)
    (η : V → E.Ground) :
    E.chiComb K V (Finsupp.mapDomain f R) η =
      ∑ c ∈ R.support, R c * (E.chi V (Quot.out (f c)) η : K) := by
  rw [chiComb, Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]

/-- An integer combination and its image in a ring have the same `χ`, cast. -/
theorem chiComb_intCast (K : Type*) [Ring K] (V : Finset ℕ) (R : E.RenamingClass V →₀ ℤ)
    (η : V → E.Ground) :
    E.chiComb K V (R.mapRange (Int.cast) Int.cast_zero) η = (E.chiComb ℤ V R η : K) := by
  rw [chiComb_apply, chiComb_apply, Int.cast_sum]
  refine (Finset.sum_subset Finsupp.support_mapRange fun c _ hc => ?_).trans
    (Finset.sum_congr rfl fun c _ => ?_)
  · rw [Finsupp.notMem_support_iff.1 hc, zero_mul]
  · rw [Finsupp.mapRange_apply, Int.cast_mul, Int.cast_natCast]

/-! ## Lemma A.10 -/

/-- Under (A1), constants outside a finite set `F` of symbols: an injective sequence of constants
in no axiom and not in `F`. -/
theorem exists_freshConstants (h1 : E.FreshConstants) {F : Set Symbol}
    (hF : F.Finite) :
    ∃ kc : ℕ → Symbol, Function.Injective kc ∧ ∀ z, (ar (kc z) = 0 ∧
      ∀ e ∈ E.axioms, kc z ∉ symbols e.1 ∧ kc z ∉ symbols e.2) ∧ kc z ∉ F := by
  let emb := Set.Infinite.natEmbedding _ (Set.Infinite.sdiff h1 hF)
  exact ⟨fun z => (emb z).1, fun a b h => emb.injective (Subtype.ext h), fun z => (emb z).2⟩

/-- Constants back to variables: if `ρ` sends `θ` to `θ'κ` modulo `E` on `V`, for `κ` sending each
variable `z` to a constant `kc z`, the constants distinct and in no axiom and no value of `θ` or
`θ'` on `V`, then `θ'` is an instance of `θ` on `V`: replace each `kc z` by `z` in `ρ`. -/
theorem isInstance_of_eqv_subst_constants {kc : ℕ → Symbol} (hk : Function.Injective kc)
    (hkE : ∀ z, ∀ e ∈ E.axioms, kc z ∉ symbols e.1 ∧ kc z ∉ symbols e.2) {V : Finset ℕ}
    {θ θ' : RankedSubst ar} (hθ : ∀ x ∈ V, ∀ z, kc z ∉ symbols (θ x))
    (hθ' : ∀ x ∈ V, ∀ z, kc z ∉ symbols (θ' x)) (ρ : RankedSubst ar)
    (h : ∀ x ∈ V, E.Eqv (subst ρ (θ x)) (subst (fun z => .app (kc z) []) (θ' x))) :
    E.IsInstance V θ' θ := by
  classical
  let kinv : Symbol → Option ℕ := fun f =>
    if h : ∃ z, kc z = f then some (Classical.choose h) else none
  have hkinv : ∀ z, kinv (kc z) = some z := fun z => by
    have h : ∃ z', kc z' = kc z := ⟨z, rfl⟩
    have hk' : kinv (kc z) = some (Classical.choose h) := dite_eq_left h
    rw [hk', hk (Classical.choose_spec h)]
  have hkinv_none : ∀ f, (∀ z, kc z ≠ f) → kinv f = none := fun f hf =>
    dite_eq_right fun ⟨z, hz⟩ => hf z hz
  have hkax : ∀ e ∈ E.axioms, ∀ f, f ∈ symbols e.1 ∨ f ∈ symbols e.2 → kinv f = none := by
    intro e he f hf
    refine hkinv_none f fun z hz => ?_
    subst hz
    rcases hf with hf | hf
    · exact (hkE z e he).1 hf
    · exact (hkE z e he).2 hf
  have hkV : ∀ u : RankedSubst ar, (∀ x ∈ V, ∀ z, kc z ∉ symbols (u x)) →
      ∀ x ∈ V, ∀ f ∈ symbols (u x), kinv f = none := by
    intro u hu x hx f hf
    refine hkinv_none f fun z hz => hu x hx z ?_
    rw [hz]
    exact hf
  refine ⟨⟨fun z => replace kinv (ρ z), fun z => respectsArity_replace kinv (ρ.respectsArity z)⟩,
    fun x hx => ?_⟩
  have h2 := eqv_replace hkax (h x hx)
  rw [replace_subst (hkV θ hθ x hx), replace_subst (hkV θ' hθ' x hx)] at h2
  have h3 : subst (fun z => replace kinv (RankedTerm.app (kc z) [])) (θ' x) = θ' x := by
    conv_rhs => rw [← subst_var_self (θ' x)]
    exact subst_congr fun z _ => replace_app_of_eq_some (hkinv z) []
  rw [h3] at h2
  exact h2.symm

/-- **Cone counts are independent** (Paper II (Algebra) at main c21fa109, Lemma A.10, ALG-197):
under (A1), (A3) and (A4), a finite combination `R` of substitutions on `V`, up to renaming,
with coefficients in a field of characteristic `0`, with `χ_R(η) = 0` for every ground
substitution `η` on `V`, is `0`. (A2) is not used: the counts of a class are read on its
representative `Quot.out`, and under (A2) every member has them (`chi_out`). -/
theorem countFaithful (h1 : E.FreshConstants) (h3 : E.GroundMatchingFinite)
    (h4 : E.RenamingsOfEquivalent) (K : Type*) [Field K] [CharZero K] : E.CountFaithful K := by
  classical
  intro V R hR
  by_contra hne
  obtain ⟨c, hc, hmin⟩ := exists_mem_forall_imp_of_trans
    (r := fun c d : E.RenamingClass V => E.IsInstance V (Quot.out c) (Quot.out d))
    (fun _ _ _ hab hbc => IsInstance.trans hab hbc) (Finsupp.support_nonempty_iff.2 hne)
  set θ := Quot.out c with hθ
  -- fresh constants, outside the axioms and the values of the classes of `R`
  set Fb : Set Symbol :=
    ⋃ d ∈ (R.support : Set (E.RenamingClass V)), ⋃ x ∈ (V : Set ℕ), symbols (Quot.out d x)
    with hFb
  have hFbfin : Fb.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun d _ =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun x _ => finite_symbols _
  obtain ⟨k, hk, hkC⟩ := exists_freshConstants h1 hFbfin
  have hkR : ∀ d ∈ R.support, ∀ x ∈ V, ∀ z, k z ∉ symbols (Quot.out d x) :=
    fun d hd x hx z hz => (hkC z).2
      (Set.mem_biUnion (Finset.mem_coe.2 hd) (Set.mem_biUnion (Finset.mem_coe.2 hx) hz))
  -- `κ`: each variable `z` to the constant `k z`, and `η := θκ`
  let κ : RankedSubst ar :=
    ⟨fun z => .app (k z) [], fun z => respectsArity_app_iff.2 ⟨(hkC z).1.1.symm, by simp⟩⟩
  have hκg : ∀ z, vars (κ z) = ∅ := fun z => by
    ext w
    simp [κ]
  have hηt : ∀ x, RespectsArity ar (subst κ (θ x)) :=
    fun x => respectsArity_subst ar κ.respectsArity _ (θ.respectsArity x)
  have hηg : ∀ x, vars (subst κ (θ x)) = ∅ := fun x => by
    ext w
    simp [mem_vars_subst, hκg]
  let η : V → E.Ground := fun x => E.groundMk (subst κ (θ x)) (hηt x) (hηg x)
  have hηrep : ∀ x (hx : x ∈ V), E.Eqv (E.rep η x) (subst κ (θ x)) :=
    fun x hx => (eqv_rep_iff η hx (hηt x) (hηg x)).2 rfl
  let κ' : newVars V θ → E.Ground := fun z => E.groundMk (κ z) (κ.respectsArity z) (hκg z)
  have hκ' : E.Factorises V θ η κ' := by
    intro x hx
    have h1 : E.Eqv (subst (E.rep κ') (θ x)) (subst κ (θ x)) :=
      eqv_subst_of_vars _ fun z hz =>
        (eqv_rep_iff κ' (vars_subset_newVars hx hz) (κ.respectsArity z) (hκg z)).2 rfl
    exact h1.trans (hηrep x hx).symm
  have hpos : 0 < E.chi V θ η := chi_pos h3 κ' hκ'
  -- the other classes do not count `η`: `θ` would be an instance of theirs
  have hzero : ∀ d ∈ R.support, d ≠ c → E.chi V (Quot.out d) η = 0 := by
    intro d hd hdc
    by_contra hne'
    obtain ⟨γ, hγ⟩ := exists_factorises_of_chi_ne_zero hne'
    have hinst : E.IsInstance V θ (Quot.out d) :=
      isInstance_of_eqv_subst_constants hk (fun z => (hkC z).1.2) (hkR d hd) (hkR c hc)
        (E.rep γ) fun x hx => (hγ x hx).trans (hηrep x hx)
    have hren := h4 V _ _ ⟨hinst, hmin d hd hinst⟩
    apply hdc
    rw [← Quot.out_eq d, ← Quot.out_eq c]
    exact (Quot.sound hren).symm
  have hsum := hR η
  rw [chiComb_apply, Finset.sum_eq_single c
    (fun d hd hdc => by rw [hzero d hd hdc, Nat.cast_zero, mul_zero])
    (fun h => absurd hc h)] at hsum
  have hchi : (E.chi V θ η : K) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  exact (Finsupp.mem_support_iff.1 hc) ((mul_eq_zero.1 hsum).resolve_right hchi)

/-! ## Lemma A.11 -/

/-- **Composition**, its first claim (Paper II (Algebra) at main c21fa109, Lemma A.11,
ALG-198): `ρσ` has the new variables of `σ` on the new variables of `ρ`. -/
theorem newVars_andThen (V : Finset ℕ) (ρ σ : RankedSubst ar) :
    newVars V (ρ.andThen σ) = newVars (newVars V ρ) σ := by
  ext w
  simp only [mem_newVars, RankedSubst.andThen_apply, mem_vars_subst]
  constructor
  · rintro ⟨x, hx, y, hy, hw⟩
    exact ⟨y, ⟨x, hx, hy⟩, hw⟩
  · rintro ⟨y, ⟨x, hx, hy⟩, hw⟩
    exact ⟨x, hx, y, hy, hw⟩

/-- **Composition** (Paper II (Algebra) at main c21fa109, Lemma A.11, ALG-198): under (A3), for
a substitution `ρ` on `V` and a substitution `σ` on the new variables of `ρ`,
`χ_{ρσ}(η) = Σ_γ χ_σ(γ)` over the factorisations `γ` of `η` through `ρ`. (A2) is not used: the
new variables are those of the chosen values. -/
theorem chi_andThen (h3 : E.GroundMatchingFinite) (V : Finset ℕ) (ρ σ : RankedSubst ar)
    (η : V → E.Ground) :
    E.chi V (ρ.andThen σ) η =
      ∑ᶠ γ : {γ : newVars V ρ → E.Ground // E.Factorises V ρ η γ},
        E.chi (newVars V ρ) σ γ.1 := by
  have hW := newVars_andThen V ρ σ
  set W := newVars V ρ with hWdef
  have : Finite {γ : W → E.Ground // E.Factorises V ρ η γ} := finite_factorisations h3 V ρ η
  have : Fintype {γ : W → E.Ground // E.Factorises V ρ η γ} := Fintype.ofFinite _
  have : ∀ γ : {γ : W → E.Ground // E.Factorises V ρ η γ},
      Finite {δ : newVars W σ → E.Ground // E.Factorises W σ γ.1 δ} :=
    fun γ => finite_factorisations h3 W σ γ.1
  rw [finsum_eq_sum_of_fintype]
  unfold chi
  let e : newVars V (ρ.andThen σ) ≃ newVars W σ := Equiv.subtypeEquivRight fun z => by rw [hW]
  have hN : ∀ z, z ∈ newVars W σ ↔ z ∈ newVars V (ρ.andThen σ) := fun z => by rw [hW]
  -- representatives agree across `e`
  have hR1 : ∀ δ : newVars V (ρ.andThen σ) → E.Ground,
      ⇑(E.rep fun w => δ (e.symm w)) = ⇑(E.rep δ) :=
    fun δ => rep_eq_rep _ δ hN fun _ _ => rfl
  have hR2 : ∀ δ' : newVars W σ → E.Ground, ⇑(E.rep fun z => δ' (e z)) = ⇑(E.rep δ') :=
    fun δ' => rep_eq_rep _ δ' (fun z => (hN z).symm) fun _ _ => rfl
  -- the factorisation `σδ` through `ρ` of a factorisation `δ` through `ρσ`
  have hground : ∀ (δ : newVars V (ρ.andThen σ) → E.Ground) (z : W),
      vars (subst (E.rep δ) (σ z)) = ∅ := fun δ z => by
    refine vars_subst_rep δ ?_
    rw [hW]
    exact vars_subset_newVars z.2
  let γOf : (newVars V (ρ.andThen σ) → E.Ground) → W → E.Ground := fun δ z =>
    E.groundMk (subst (E.rep δ) (σ z))
      (respectsArity_subst ar (E.rep δ).respectsArity _ (σ.respectsArity z)) (hground δ z)
  have hR3 : ∀ δ z (hz : z ∈ W), E.Eqv (E.rep (γOf δ) z) (subst (E.rep δ) (σ z)) :=
    fun δ z hz => (eqv_rep_iff (γOf δ) hz _ _).2 rfl
  have hγOf : ∀ δ : {δ // E.Factorises V (ρ.andThen σ) η δ},
      E.Factorises V ρ η (γOf δ.1) := by
    intro δ x hx
    have h := δ.2 x hx
    rw [RankedSubst.andThen_apply, subst_subst] at h
    exact (eqv_subst_of_vars _ fun y hy => hR3 δ.1 y (vars_subset_newVars hx hy)).trans h
  have hδOf : ∀ δ : {δ // E.Factorises V (ρ.andThen σ) η δ},
      E.Factorises W σ (γOf δ.1) fun w => δ.1 (e.symm w) := by
    intro δ z hz
    rw [hR1]
    exact (hR3 δ.1 z hz).symm
  have hinv : ∀ p : (Σ γ : {γ : W → E.Ground // E.Factorises V ρ η γ},
      {δ : newVars W σ → E.Ground // E.Factorises W σ γ.1 δ}),
      E.Factorises V (ρ.andThen σ) η fun z => p.2.1 (e z) := by
    intro p x hx
    rw [hR2, RankedSubst.andThen_apply, subst_subst]
    exact (eqv_subst_of_vars _ fun y hy => p.2.2 y (vars_subset_newVars hx hy)).trans
      (p.1.2 x hx)
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun δ => ⟨⟨γOf δ.1, hγOf δ⟩, ⟨fun w => δ.1 (e.symm w), hδOf δ⟩⟩
      invFun := fun p => ⟨fun z => p.2.1 (e z), hinv p⟩
      left_inv := fun δ => Subtype.ext (funext fun z => by simp)
      right_inv := fun p => by
        refine Sigma.subtype_ext (Subtype.ext (funext fun z => ?_)) (funext fun w => by simp)
        let δ : newVars V (ρ.andThen σ) → E.Ground := fun z => p.2.1 (e z)
        show γOf δ z = p.1.1 z
        have h := p.2.2 z z.2
        rw [← hR2 p.2.1] at h
        exact ((eqv_rep_iff p.1.1 z.2
          (respectsArity_subst ar (E.rep δ).respectsArity _ (σ.respectsArity z))
          (hground δ z)).1 h.symm).symm }

end EquationalTheory

end Contraction
