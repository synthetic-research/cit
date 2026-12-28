import TranscendentalSyntaxMathlib.Lists.ModuloTheories.IndicatorCombinations
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.GroundMatching

/-!
# The indicator system

Paper II (Algebra) at main c21fa109, Theorem 3.42(3) (*The indicator rule*, ALG-192), the direction
from property (F) to a contraction: ranked lists modulo `E` as a linear contraction system that
contracts along every matching by the indicator rule.

* `RankedList.indicatorContract`: the contraction of a ranked list `M` along a set `N` of pairs,
  `Σ_θ R(θ) [Lθ]`, for the list `L` of the positions of `M` outside the pairs and the combination
  `R = indicatorComb` of the ground unifiers of the equations of the pairs (`RankedList.equations`)
  on a finite set `V` of variables that holds those of `M`.
* `RankedList.indicatorContract_congr_vars` and `RankedList.indicatorContract_variant`: it does not
  depend on `V`, nor on the variant of `M`, by count-faithfulness: renaming and extending `V` rename
  and extend `R` (`indicatorComb_rename`, `indicatorComb_extend`), as the ground unifiers on `V ∪ W`
  are those whose restriction to `V` is one (`EquationalTheory.solPairs_union`).
* `RankedConfiguration.indicatorContract`: so it is defined on configurations
  (`RankedConfiguration.indicatorContract_mk`), with the positions outside the pairs.
* `indicatorSystem`: the system, with the types of Proposition 3.17(2) (ALG-023), the positions,
  types, transports and products of `RankedConfiguration`, and this contraction.

Its axioms are in `IndicatorAxioms.lean`.

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `flip` and `flip_flip`; from
`Sources/RankedTerms.lean`, `RankedTerm` with `Equation`, `RespectsArity`, `subst`, `subst_var` and
`var`. From this package: from `ContractionSystems/ContractionSystem.lean`,
`LinearContractionSystem` with `Compl`, `compl_symm`, `contract`, `isSome_sym`, `mul`,
`mul_assoc_of_disjoint`, `mul_comm_of_disjoint`, `one`, `one_mul_eq`, `positions`,
`positions_contract`, `positions_mul`, `positions_one`, `positions_smul`, `smul_eq_self`,
`smul_mul`, `sym`, `sym_eq`, `typ`, `typ_mul_left`, `typ_mul_right` and `typ_smul`,
`mem_pairSupport`, `pairSupport`; from `EquationalTheories/Terms.lean`, in `RankedTerm`,
`subst_subst` and `vars`; from `EquationalTheories/Theories.lean`, `EquationalTheory` with `Eqv`,
`Eqv.refl`, `Eqv.symm`, `Eqv.trans`, `Eqv.vars_eq`, `Regular`, `eqv_subst` and `eqv_subst_of_vars`;
from `EquationalTheories/Substitutions.lean`, in `EquationalTheory`, `Ground`,
`GroundMatchingFinite`, `RenamingClass`, `Sol`, `Unifies` and `rep`, and, in `RankedSubst`,
`respectsArity`; from `EquationalTheories/Elimination.lean`, in `EquationalTheory`,
`subst_rep_restrict`; from `EquationalTheories/Counts.lean`, in `EquationalTheory`, `CountFaithful`,
`PropertyF` and `chiComb`; from `RankedLists.lean`, `RankedList` with `Ranked`, `Ranked.sdiff`,
`VariantMod`, `item`, `mem_vars`, `positions`, `positions_sdiff`, `sdiff`, `subst`, `vars`,
`vars_sdiff_subset` and `vars_subset`, `mem_vars_subst_rename`, and, in `RankedItem`, `arg` and
`head`; from `Configurations.lean`, `RankedConfiguration` with `inst`, `instClass`,
`inst_eq_of_renaming`, `mk`, `mk_eq_mk`, `mk_eq_mk_of_eqv`, `mul_assoc`, `mul_comm_of_disjoint`,
`one_mul`, `positions`, `positions_mul`, `positions_one`, `positions_smul`, `smul_eq_self`,
`smul_mul`, `typ`, `typ_mul_of_mem_left`, `typ_mul_of_mem_right` and `typ_smul`; from
`Unifiers.lean`, in `EquationalTheory`, `UnifiesPairs`; from `Rules.lean`, `shift`, and, in
`EquationalTheory`, `extendClass` and `renameClass`, and, in `RankedSubst`, `extendId`,
`extendId_of_notMem`, `renameVars` and `renameVars_apply`; from `GroundMatching.lean`, in
`EquationalTheory`, `SolPairs`; from `IndicatorCombinations.lean`, in `EquationalTheory`,
`indicatorComb`, `indicatorComb_extend`, `indicatorComb_rename`, `propertyFList` and
`rep_comp_perm`.

From Mathlib, the main notions only: `Finsupp.mapDomain`, `Quot.out` and `Sym2`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ} {E : EquationalTheory Symbol ar}
  {k : Type*} [Field k] {Pos : Type v}

/-! ## The equations of the pairs -/

namespace RankedList

/-- The equation of a pair of positions: the arguments of its two items, in the order of
`Quot.out`, which plays no part (`unifies_equations_iff`). -/
noncomputable def pairEquation (M : RankedList Symbol Pos) (P : Sym2 Pos) : Equation Symbol :=
  ((M.item (Quot.out P).1).arg, (M.item (Quot.out P).2).arg)

/-- The equations of the pairs of `N`. -/
noncomputable def equations (M : RankedList Symbol Pos) (N : Finset (Sym2 Pos)) :
    List (Equation Symbol) :=
  N.toList.map M.pairEquation

/-- The equations in the list are those of the pairs of `N`. -/
theorem mem_equations {M : RankedList Symbol Pos} {N : Finset (Sym2 Pos)} {e : Equation Symbol} :
    e ∈ M.equations N ↔ ∃ P ∈ N, M.pairEquation P = e := by
  simp [equations]

/-- A substitution unifies the equations of the pairs of `N` exactly when it unifies the
arguments at the two positions of every pair. -/
theorem unifies_equations_iff {M : RankedList Symbol Pos} {N : Finset (Sym2 Pos)}
    {θ : ℕ → RankedTerm Symbol} : E.Unifies (M.equations N) θ ↔ E.UnifiesPairs M N θ := by
  constructor
  · intro h P hP
    have hP' := h _ (mem_equations.2 ⟨P, hP, rfl⟩)
    have key : ∀ r ∈ P, E.Eqv (RankedTerm.subst θ (M.item r).arg)
        (RankedTerm.subst θ (M.item (Quot.out P).1).arg) := by
      intro r hr
      have hr' : r ∈ (Quot.mk _ (Quot.out P) : Sym2 Pos) := by
        rw [Quot.out_eq]
        exact hr
      rcases Sym2.mem_iff.1 hr' with rfl | rfl
      · exact EquationalTheory.Eqv.refl _
      · exact hP'.symm
    intro p hp q hq
    exact (key p hp).trans (key q hq).symm
  · intro h e he
    obtain ⟨P, hP, rfl⟩ := mem_equations.1 he
    exact h P hP _ (Sym2.out_fst_mem P) _ (Sym2.out_snd_mem P)

variable [DecidableEq Pos]

/-- The equations of the pairs of `N`, with `N` on the positions of `M`, have their variables in
those of `M`. -/
theorem vars_equations_subset {M : RankedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hN : pairSupport N ⊆ M.positions) :
    ∀ e ∈ M.equations N, RankedTerm.vars e.1 ⊆ M.vars ∧ RankedTerm.vars e.2 ⊆ M.vars := by
  intro e he
  obtain ⟨P, hP, rfl⟩ := mem_equations.1 he
  exact ⟨vars_subset (hN (mem_pairSupport.2 ⟨P, hP, Sym2.out_fst_mem P⟩)),
    vars_subset (hN (mem_pairSupport.2 ⟨P, hP, Sym2.out_snd_mem P⟩))⟩

/-- The equations of the pairs of `N`, with `N` on the positions of a ranked list `M`, are between
ranked terms. -/
theorem respectsArity_equations {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) :
    ∀ e ∈ M.equations N, RespectsArity ar e.1 ∧ RespectsArity ar e.2 := by
  intro e he
  obtain ⟨P, hP, rfl⟩ := mem_equations.1 he
  exact ⟨hM _ (hN (mem_pairSupport.2 ⟨P, hP, Sym2.out_fst_mem P⟩)),
    hM _ (hN (mem_pairSupport.2 ⟨P, hP, Sym2.out_snd_mem P⟩))⟩

end RankedList

namespace EquationalTheory

/-- The ground unifiers of the pairs are those of their equations. -/
theorem solPairs_eq_sol (V : Finset ℕ) (M : RankedList Symbol Pos) (N : Finset (Sym2 Pos)) :
    E.SolPairs V M N = E.Sol V (M.equations N) :=
  Set.ext fun _ => RankedList.unifies_equations_iff.symm

variable [DecidableEq Pos]

/-- Under (A2), (A3) and property (F), the ground unifiers on `V` of the pairs of `N`, on the
positions of a ranked list `M` with its variables in `V`, have a combination of unifiers with the
count of their indicator function. -/
theorem exists_chiComb_solPairs (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) {M : RankedList Symbol Pos} (hM : M.Ranked ar) {V : Finset ℕ}
    (hV : M.vars ⊆ V) {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) :
    ∃ R : E.RenamingClass V →₀ k, ∀ η, E.chiComb k V R η = (E.SolPairs V M N).indicator 1 η := by
  rw [solPairs_eq_sol]
  obtain ⟨R, -, hR⟩ := propertyFList hE h3 hF _ (RankedList.respectsArity_equations hM hN) V
    fun e he => ⟨((RankedList.vars_equations_subset hN) e he).1.trans hV,
      ((RankedList.vars_equations_subset hN) e he).2.trans hV⟩
  exact ⟨R, hR⟩

/-- The ground unifiers on `V ∪ W` of the pairs of a list with its variables in `V` are those whose
restriction to `V` is one. -/
theorem solPairs_union {M : RankedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hN : pairSupport N ⊆ M.positions) {V W : Finset ℕ} (hV : M.vars ⊆ V) :
    E.SolPairs (V ∪ W) M N =
      {η | Finset.restrict₂ (π := fun _ => E.Ground) Finset.subset_union_left η ∈
        E.SolPairs V M N} := by
  have hvars := RankedList.vars_equations_subset hN
  ext η
  simp only [EquationalTheory.solPairs_eq_sol, Set.mem_ofPred_eq, EquationalTheory.Sol]
  refine forall₂_congr fun e he => ?_
  rw [EquationalTheory.subst_rep_restrict _ η ((hvars e he).1.trans hV),
    EquationalTheory.subst_rep_restrict _ η ((hvars e he).2.trans hV)]

end EquationalTheory

/-! ## Contraction of a ranked list -/

namespace RankedList

/-- `[Lθ]` on classes does not depend on the proofs that `L` is ranked and has its variables in
`V`, and lists that are equal give it alike. -/
theorem instClass_congr {L L' : RankedList Symbol Pos} (h : L = L') {V : Finset ℕ}
    (hL : L.Ranked ar) (hL' : L'.Ranked ar) (hV : L.vars ⊆ V) (hV' : L'.vars ⊆ V)
    (c : E.RenamingClass V) : instClass L hL hV c = instClass L' hL' hV' c := by
  subst h
  rfl

/-- Extending by the identity on variables outside those of `L` keeps `[Lθ]`. -/
theorem instClass_extendClass {L : RankedList Symbol Pos} (hL : L.Ranked ar) {V W : Finset ℕ}
    (hVW : Disjoint V W) (hV : L.vars ⊆ V) (hV' : L.vars ⊆ V ∪ W) (c : E.RenamingClass V) :
    instClass L hL hV' (EquationalTheory.extendClass W c) = instClass L hL hV c := by
  induction c using Quot.ind with
  | mk θ =>
    refine (inst_eq_of_renaming (V := V) ⟨shift W, fun y₁ _ y₂ _ h => ?_, fun x hx => ?_⟩ hL
      hV).symm
    · simpa only [shift, Nat.add_right_cancel_iff] using h
    · show E.Eqv (θ.extendId W x) _
      rw [RankedSubst.extendId_of_notMem θ (Finset.disjoint_left.1 hVW hx)]
      exact EquationalTheory.Eqv.refl _

variable [DecidableEq Pos]

variable (E k) in
/-- The contraction of the configuration of a ranked list `M`, with its variables in `V`, along a
set of pairs `N`: `Σ_θ I_N(θ) [Lθ]`, for the list `L` of the positions outside the pairs and the
combination `I_N` on `V` whose count is the indicator function of the ground unifiers of the
equations of the pairs (`EquationalTheory.indicatorComb`). -/
noncomputable def indicatorContract (M : RankedList Symbol Pos) (hM : M.Ranked ar)
    (V : Finset ℕ) (hV : M.vars ⊆ V) (N : Finset (Sym2 Pos)) : RankedConfiguration E Pos →₀ k :=
  (E.indicatorComb k V (E.SolPairs V M N)).mapDomain
    (instClass (M.sdiff (pairSupport N)) (hM.sdiff _) ((M.vars_sdiff_subset _).trans hV))

/-- The contraction is the same for equal sets of variables. -/
theorem indicatorContract_eq_of_eq {M : RankedList Symbol Pos}
    {hM : M.Ranked ar} {V V' : Finset ℕ} (h : V = V') (hV : M.vars ⊆ V) (hV' : M.vars ⊆ V')
    (N : Finset (Sym2 Pos)) :
    indicatorContract E k M hM V hV N = indicatorContract E k M hM V' hV' N := by
  subst h
  rfl

/-- **Independent of the rest**: under (A2), (A3), property (F) and count-faithfulness, the
contraction of a ranked list along a set of pairs on its positions does not depend on the set of
variables that holds those of the list. -/
theorem indicatorContract_congr_vars (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) {V V' : Finset ℕ}
    (hV : M.vars ⊆ V) (hV' : M.vars ⊆ V') :
    indicatorContract E k M hM V hV N = indicatorContract E k M hM V' hV' N := by
  classical
  suffices key : ∀ {V W : Finset ℕ} (hVW : Disjoint V W) (hV : M.vars ⊆ V)
      (hV' : M.vars ⊆ V ∪ W),
      indicatorContract E k M hM V hV N = indicatorContract E k M hM (V ∪ W) hV' N by
    have h1 := key (W := V' \ V) Finset.disjoint_sdiff hV
      (hV.trans Finset.subset_union_left)
    have h2 := key (V := V') (W := V \ V') Finset.disjoint_sdiff hV'
      (hV'.trans Finset.subset_union_left)
    have hU : V ∪ V' \ V = V' ∪ V \ V' := by
      rw [Finset.union_sdiff_self_eq_union, Finset.union_sdiff_self_eq_union, Finset.union_comm]
    rw [h1, h2]
    exact indicatorContract_eq_of_eq hU _ _ N
  intro V W hVW hV hV'
  unfold indicatorContract
  rw [EquationalTheory.solPairs_union hN hV, EquationalTheory.indicatorComb_extend hE hc hVW
    (EquationalTheory.exists_chiComb_solPairs hE h3 hF hM hV hN), ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr rfl fun c _ =>
    (instClass_extendClass (hM.sdiff _) hVW ((M.vars_sdiff_subset _).trans hV) _ c).symm

end RankedList

namespace RankedList

/-! ## Variants -/

/-- Under (A2), a variant of a list by the renaming `σ`, modulo `E`, has its variables in those of
the list renamed. -/
theorem vars_subset_map_of_variant (hE : E.Regular) {M M' : RankedList Symbol Pos}
    {σ : Equiv.Perm ℕ} (hpos : M.positions = M'.positions)
    (hσ : ∀ p ∈ M.positions, (M'.item p).head = (M.item p).head ∧
      E.Eqv (M'.item p).arg (RankedTerm.subst (fun x => .var (σ x)) (M.item p).arg))
    {V : Finset ℕ} (hV : M.vars ⊆ V) : M'.vars ⊆ V.map σ.toEmbedding := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := mem_vars.1 hx
  have hp' : p ∈ M.positions := hpos ▸ hp
  rw [EquationalTheory.Eqv.vars_eq hE (hσ p hp').2] at hx
  obtain ⟨y, hy, rfl⟩ := Contraction.mem_vars_subst_rename.1 hx
  exact Finset.mem_map_of_mem σ.toEmbedding (hV (vars_subset hp' hy))

/-- A variant of a list by the renaming `σ`, modulo `E`, gives with `θσ⁻¹` the configuration
that the list gives with `θ`. -/
theorem instClass_renameClass_of_variant {L L' : RankedList Symbol Pos} (hL : L.Ranked ar)
    (hL' : L'.Ranked ar) {σ : Equiv.Perm ℕ} (hpos : L.positions = L'.positions)
    (hσ : ∀ p ∈ L.positions, (L'.item p).head = (L.item p).head ∧
      E.Eqv (L'.item p).arg (RankedTerm.subst (fun x => .var (σ x)) (L.item p).arg))
    {V : Finset ℕ} (hV : L.vars ⊆ V) (hV' : L'.vars ⊆ V.map σ.toEmbedding)
    (c : E.RenamingClass V) :
    instClass L' hL' hV' (EquationalTheory.renameClass σ c) = instClass L hL hV c := by
  induction c using Quot.ind with
  | mk θ =>
    show inst L' hL' (θ.renameVars σ) = inst L hL θ
    refine (mk_eq_mk_of_eqv (L := L.subst θ) (L' := L'.subst (θ.renameVars σ)) hpos
      fun p hp => ⟨(hσ p hp).1, ?_⟩).symm
    show E.Eqv (RankedTerm.subst (θ.renameVars σ) (L'.item p).arg)
      (RankedTerm.subst θ (L.item p).arg)
    refine (EquationalTheory.eqv_subst (hσ p hp).2 (θ.renameVars σ).respectsArity).trans ?_
    rw [RankedTerm.subst_subst]
    refine EquationalTheory.eqv_subst_of_vars _ fun x _ => ?_
    rw [subst_var, RankedSubst.renameVars_apply, Equiv.symm_apply_apply]
    exact EquationalTheory.Eqv.refl _

variable [DecidableEq Pos]

/-- The ground unifiers of the pairs on a variant of a list by the renaming `σ`, modulo `E`, are
those on the list, read through `σ`. -/
theorem solPairs_variant {M M' : RankedList Symbol Pos} {σ : Equiv.Perm ℕ}
    (hσ : ∀ p ∈ M.positions, (M'.item p).head = (M.item p).head ∧
      E.Eqv (M'.item p).arg (RankedTerm.subst (fun x => .var (σ x)) (M.item p).arg))
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) {V : Finset ℕ}
    (hV : M.vars ⊆ V) :
    E.SolPairs (V.map σ.toEmbedding) M' N =
      {η | (fun y : V => η ⟨σ y, Finset.mem_map_of_mem σ.toEmbedding y.2⟩) ∈
        E.SolPairs V M N} := by
  ext η
  have key : ∀ p ∈ M.positions, E.Eqv (RankedTerm.subst (E.rep η) (M'.item p).arg)
      (RankedTerm.subst
        (E.rep fun y : V => η ⟨σ y, Finset.mem_map_of_mem σ.toEmbedding y.2⟩)
        (M.item p).arg) := by
    intro p hp
    refine (EquationalTheory.eqv_subst (hσ p hp).2 (E.rep η).respectsArity).trans ?_
    rw [RankedTerm.subst_subst]
    refine EquationalTheory.eqv_subst_of_vars _ fun x hx => ?_
    rw [subst_var, EquationalTheory.rep_comp_perm σ η (hV (vars_subset hp hx))]
    exact EquationalTheory.Eqv.refl _
  show E.UnifiesPairs M' N (E.rep η) ↔ E.UnifiesPairs M N _
  refine forall₂_congr fun P hP => forall₂_congr fun p hp => forall₂_congr fun q hq => ?_
  have hp' := hN (mem_pairSupport.2 ⟨P, hP, hp⟩)
  have hq' := hN (mem_pairSupport.2 ⟨P, hP, hq⟩)
  constructor
  · intro h
    exact ((key p hp').symm.trans h).trans (key q hq')
  · intro h
    exact ((key p hp').trans h).trans (key q hq').symm

/-- **Variants contract alike**: under (A2), (A3), property (F) and count-faithfulness, a variant
of a ranked list by the renaming `σ`, modulo `E`, contracts along a set of pairs on its positions,
with its variables in those of the list renamed, as the list does. -/
theorem indicatorContract_variant (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {M M' : RankedList Symbol Pos}
    (hM : M.Ranked ar) (hM' : M'.Ranked ar) {σ : Equiv.Perm ℕ}
    (hpos : M.positions = M'.positions)
    (hσ : ∀ p ∈ M.positions, (M'.item p).head = (M.item p).head ∧
      E.Eqv (M'.item p).arg (RankedTerm.subst (fun x => .var (σ x)) (M.item p).arg))
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) {V : Finset ℕ}
    (hV : M.vars ⊆ V) (hV' : M'.vars ⊆ V.map σ.toEmbedding) :
    indicatorContract E k M' hM' (V.map σ.toEmbedding) hV' N =
      indicatorContract E k M hM V hV N := by
  unfold indicatorContract
  rw [solPairs_variant hσ hN hV, EquationalTheory.indicatorComb_rename hE hc σ
    (EquationalTheory.exists_chiComb_solPairs hE h3 hF hM hV hN), ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr rfl fun c _ => ?_
  have hpos' : (M.sdiff (pairSupport N)).positions = (M'.sdiff (pairSupport N)).positions := by
    rw [positions_sdiff, positions_sdiff, hpos]
  exact instClass_renameClass_of_variant (hM.sdiff _) (hM'.sdiff _) hpos'
    (fun p hp => hσ p (Finset.mem_sdiff.1 hp).1) _ _ c

end RankedList

/-! ## The indicator system -/

namespace RankedConfiguration

/-- A configuration is that of the list of its representative. -/
theorem mk_out (C : RankedConfiguration E Pos) :
    (mk (Quotient.out C).1 (Quotient.out C).2 : RankedConfiguration E Pos) = C :=
  Quotient.out_eq C

/-- `[Lθ]` has the positions of `L`. -/
theorem positions_instClass {L : RankedList Symbol Pos} (hL : L.Ranked ar) {V : Finset ℕ}
    (hV : L.vars ⊆ V) (c : E.RenamingClass V) : (instClass L hL hV c).positions = L.positions := by
  induction c using Quot.ind with
  | mk θ => rfl

variable [DecidableEq Pos]

/-- `[Lθ]` has the types of `L`. -/
theorem typ_instClass {L : RankedList Symbol Pos} (hL : L.Ranked ar) {V : Finset ℕ}
    (hV : L.vars ⊆ V) (c : E.RenamingClass V) (p : Pos) :
    (instClass L hL hV c).typ p = (mk L hL : RankedConfiguration E Pos).typ p := by
  induction c using Quot.ind with
  | mk θ => rfl

variable (E k) in
/-- The contraction of a configuration along a set of pairs, read on the list of its
representative (`RankedList.indicatorContract`); every variant gives the same along a matching
(`indicatorContract_mk`). -/
noncomputable def indicatorContract (C : RankedConfiguration E Pos) (N : Finset (Sym2 Pos)) :
    RankedConfiguration E Pos →₀ k :=
  (Quotient.out C).1.indicatorContract E k (Quotient.out C).2 (Quotient.out C).1.vars
    Finset.Subset.rfl N

/-- Under (A2), (A3), property (F) and count-faithfulness, two ranked lists with the same
configuration contract alike along a set of pairs on their positions. -/
theorem indicatorContract_eq_of_mk_eq (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {L M : RankedList Symbol Pos}
    (hL : L.Ranked ar) (hM : M.Ranked ar)
    (hq : (mk L hL : RankedConfiguration E Pos) = mk M hM) {N : Finset (Sym2 Pos)}
    (hN : pairSupport N ⊆ M.positions) {V V' : Finset ℕ} (hV : L.vars ⊆ V) (hV' : M.vars ⊆ V') :
    L.indicatorContract E k hL V hV N = M.indicatorContract E k hM V' hV' N := by
  obtain ⟨hpos, σ, hσ⟩ : L.VariantMod E M := mk_eq_mk.1 hq
  have hNL : pairSupport N ⊆ L.positions := hpos ▸ hN
  have hvars := RankedList.vars_subset_map_of_variant hE hpos hσ hV
  rw [← RankedList.indicatorContract_variant hE h3 hF hc hL hM hpos hσ hNL hV hvars]
  exact RankedList.indicatorContract_congr_vars hE h3 hF hc hM hN _ _

/-- Under (A2), (A3), property (F) and count-faithfulness, the configuration of a ranked list
contracts along a set of pairs on its positions as the list does, with its variables in any `V`
that holds them. -/
theorem indicatorContract_mk (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) {V : Finset ℕ}
    (hV : M.vars ⊆ V) :
    indicatorContract E k (mk M hM) N = M.indicatorContract E k hM V hV N :=
  indicatorContract_eq_of_mk_eq hE h3 hF hc _ hM (mk_out _) hN _ hV

/-- Every configuration of a contraction has the positions outside the pairs. -/
theorem positions_of_mem_indicatorContract {C D : RankedConfiguration E Pos}
    {N : Finset (Sym2 Pos)} (hD : D ∈ (indicatorContract E k C N).support) :
    D.positions = C.positions \ pairSupport N := by
  classical
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hD)
  rw [positions_instClass, RankedList.positions_sdiff]
  conv_rhs => rw [← mk_out C]
  rfl

end RankedConfiguration

variable (E k Pos) in
/-- **The indicator system** (Paper II at main c21fa109, Theorem 3.42(3), ALG-192): ranked lists
modulo `E` as a linear contraction system, with the types of ranked lists and the contraction of
the indicator rule along every matching (`RankedConfiguration.indicatorContract`). -/
noncomputable def indicatorSystem [DecidableEq Pos] :
    LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos) where
  Compl a b := ∃ (s : Sign) (f : Symbol), a = some (s, f) ∧ b = some (s.flip, f)
  compl_symm := by
    rintro _ _ ⟨s, f, rfl, rfl⟩
    exact ⟨s.flip, f, rfl, by rw [Sign.flip_flip]⟩
  sym := Option.map Prod.snd
  isSome_sym := by
    rintro _ _ ⟨s, f, rfl, rfl⟩
    rfl
  sym_eq := by
    rintro _ _ ⟨s, f, rfl, rfl⟩
    rfl
  positions := RankedConfiguration.positions
  typ := RankedConfiguration.typ
  positions_smul := RankedConfiguration.positions_smul
  typ_smul := RankedConfiguration.typ_smul
  smul_eq_self := RankedConfiguration.smul_eq_self
  mul := (· * ·)
  one := 1
  positions_one := RankedConfiguration.positions_one
  positions_mul _ := RankedConfiguration.positions_mul _ _
  typ_mul_left _ hp := RankedConfiguration.typ_mul_of_mem_left hp
  typ_mul_right h hp :=
    RankedConfiguration.typ_mul_of_mem_right (Finset.disjoint_right.1 h hp) hp
  smul_mul := RankedConfiguration.smul_mul
  mul_comm_of_disjoint := RankedConfiguration.mul_comm_of_disjoint
  mul_assoc_of_disjoint _ _ _ := RankedConfiguration.mul_assoc _ _ _
  one_mul_eq := RankedConfiguration.one_mul
  contract := RankedConfiguration.indicatorContract E k
  positions_contract _ _ hD := RankedConfiguration.positions_of_mem_indicatorContract hD

end Contraction
