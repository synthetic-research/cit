import TranscendentalSyntaxMathlib.Lists.ModuloTheories.IndicatorSystem
import TranscendentalSyntaxMathlib.ContractionSystems.MergingSets
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.IndicatorRule

/-!
# The axioms of the indicator system

Paper II (Algebra) at main c21fa109, Theorem 3.42(3) (*The indicator rule*, ALG-192): under (A2),
(A3), property (F) and count-faithfulness, the indicator system (`indicatorSystem`) has the types
of ranked lists exactly (`indicatorSystem_exact`), contracts by unifiers and by every indicator
rule, and satisfies (C1)-(C4), (H1), (H2) and, with two positions at least, (R).

* (C1), `indicatorSystem_typesKept`: the configurations `[Lθ]` keep the heads of `L`.
* (C2), `indicatorSystem_natural`: transporting a list transports the equations of its pairs, and
  keeps the combination.
* (C3), `indicatorSystem_local`: in a product with a list `M'` renamed apart, the equations of the
  pairs are those of `M`; the combination on the variables of both is that on `M`, each class
  extended by the identity (`indicatorComb_extend`).
* (C4), `indicatorSystem_staged`: the ground unifiers of `N ∪ N'` are those of `N` whose instance
  solves `N'`; the combinations compose as in `chiComb_compose`, and count-faithfulness identifies
  the result.
* `indicatorSystem_contractsByUnifiers`, `indicatorSystem_eliminatesRanked` ((H1)),
  `indicatorSystem_deletesRanked` ((H2)), `indicatorSystem_contractsByRule` and
  `indicatorSystem_realised` ((R)).

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `flip`; from
`Sources/RankedTerms.lean`, `RankedTerm` with `RespectsArity`, `subst`, `subst_var` and `var`. From
this package: from `ContractionSystems/ContractionSystem.lean`, `mem_pairSupport`, `pairSupport`,
and, in `LinearContractionSystem`, `Local`, `Natural`, `Realised`, `Staged` and `TypesKept`; from
`ContractionSystems/MergingSets.lean`, `disjoint_pairSupport_of_isMatchingOf`; from
`ContractionSystems/SelectedContractions.lean`, in `LinearContractionSystem`,
`pairSupport_singleton`; from `ContractionSystems/TypedSets.lean`, `pairSupport_empty`,
`pairSupport_image_map`, `pairSupport_singleton`, `pairSupport_union`, and, in `IsMatchingOf`,
`pairSupport_subset`; from `EquationalTheories/Terms.lean`, in `RankedTerm`, `mem_vars_subst`,
`subst_congr`, `subst_var_self`, `vars` and `vars_var`; from `EquationalTheories/Theories.lean`,
`EquationalTheory` with `Eqv`, `Eqv.refl`, `Eqv.symm` and `Regular`; from
`EquationalTheories/Substitutions.lean`, `RankedSubst` with `andThen`, `mem_newVars`, `newVars`,
`respectsArity` and `toFun`, and, in `EquationalTheory`, `Ground`, `GroundMatchingFinite`,
`Renaming`, `RenamingClass`, `Sol` and `rep`; from `EquationalTheories/Elimination.lean`,
`substEquations`, and, in `EquationalTheory`, `subst_rep_restrict`, and, in `RankedSubst`, `single`;
from `EquationalTheories/Counts.lean`, in `EquationalTheory`, `CountFaithful`, `Factorises`,
`PropertyF` and `chiComb`; from `RankedLists.lean`, `RankedItem` with `arg` and `head`, `RankedList`
with `Apart`, `Ranked`, `Ranked.glue`, `Ranked.sdiff`, `Ranked.subst`, `Ranked.transport`, `glue`,
`item`, `item_glue_of_mem`, `item_glue_of_not_mem`, `mem_vars_subst`, `positions`,
`positions_sdiff`, `sdiff`, `sdiff_sdiff`, `sdiff_subst`, `subst`, `subst_subst`, `transport`,
`vars`, `vars_glue_subset`, `vars_sdiff_subset`, `vars_subset` and `vars_transport`; from
`Configurations.lean`, `RankedConfiguration` with `exists_apart`, `ind`, `inst`, `instClass`,
`instClass_mk`, `inst_id`, `mk`, `mk_eq_mk_of_eqOn`, `mk_mul_mk_of_apart`, `positions`, `smul_mk`,
`typ` and `typ_mk_of_mem`; from `Unifiers.lean`, in `EquationalTheory`, `UnifiesPairs`, and, in
`LinearContractionSystem`, `ContractsByUnifiers`, `DeletesRanked`, `EliminatesRanked`,
`OnRankedLists.compl_heads`, `OnRankedLists.mul_eq`, `OnRankedLists.positions_eq` and
`OnRankedLists.typ_eq`; from `Rules.lean`, `IsEquationOn`, `shift_notMem`, and, in
`EquationalTheory`, `Rule`, `Rule.IsIndicatorRule` and `Rule.contractPair`, and, in
`LinearContractionSystem`, `ContractsByRule`, and, in `RankedSubst`, `extendId`, `extendId_of_mem`
and `extendId_of_notMem`; from `GroundMatching.lean`, in `EquationalTheory`, `SolPairs`; from
`IndicatorRule.lean`, in `LinearContractionSystem`, `OnRankedLists.Exact` and
`OnRankedLists.Exact.compl_iff`; from `IndicatorCombinations.lean`, in `EquationalTheory`,
`chiComb_compose`, `chiComb_indicatorComb`, `eq_indicatorComb`, `indicatorComb`,
`indicatorComb_extend`, `indicatorComb_single`, `indicatorComb_sol`, `indicatorComb_univ`,
`indicator_one_congr` and `mem_sol_substEquations_iff`; from `IndicatorSystem.lean`,
`RankedConfiguration.indicatorContract`, `RankedList.indicatorContract`, `indicatorSystem`, and, in
`EquationalTheory`, `exists_chiComb_solPairs` and `solPairs_eq_sol`, and, in `RankedConfiguration`,
`indicatorContract_mk`, `mk_out`, `positions_instClass` and `typ_instClass`, and, in `RankedList`,
`equations`, `instClass_congr`, `instClass_extendClass`, `respectsArity_equations`,
`unifies_equations_iff` and `vars_equations_subset`.

From Mathlib, the main notions only: `Finsupp.mapDomain`, `Finsupp.sum_mapDomain_index` and
`Quot.out`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration
open RankedSubst (newVars mem_newVars)

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ} {E : EquationalTheory Symbol ar}
  {k : Type*} [Field k] {Pos : Type v}

/-! ## The unifiers of the pairs -/

namespace RankedList

/-- The unifiers of a single pair are those of its two arguments. -/
theorem unifiesPairs_singleton_iff {M : RankedList Symbol Pos} {p q : Pos}
    {θ : ℕ → RankedTerm Symbol} :
    E.UnifiesPairs M {s(p, q)} θ ↔
      E.Eqv (RankedTerm.subst θ (M.item p).arg) (RankedTerm.subst θ (M.item q).arg) := by
  constructor
  · intro h
    exact h _ (Finset.mem_singleton_self _) p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q)
  · intro h P hP r hr r' hr'
    rw [Finset.mem_singleton.1 hP] at hr hr'
    obtain rfl | rfl := Sym2.mem_iff.1 hr <;> obtain rfl | rfl := Sym2.mem_iff.1 hr' <;>
      first
      | exact EquationalTheory.Eqv.refl _
      | exact h
      | exact h.symm

/-- The equations of the pairs of an instance are the instances of the equations of the pairs. -/
theorem equations_subst (θ : ℕ → RankedTerm Symbol) (M : RankedList Symbol Pos)
    (N : Finset (Sym2 Pos)) : (M.subst θ).equations N = substEquations θ (M.equations N) := by
  simp only [equations, substEquations, List.map_map]
  rfl

variable [DecidableEq Pos]

/-- A list transported by `π` has, along the pairs moved by `π`, the unifiers that the list has
along the pairs. -/
theorem unifiesPairs_transport_iff (π : Equiv.Perm Pos) {M : RankedList Symbol Pos}
    {N : Finset (Sym2 Pos)} {θ : ℕ → RankedTerm Symbol} :
    E.UnifiesPairs (M.transport π) (N.image (Sym2.map π)) θ ↔ E.UnifiesPairs M N θ := by
  constructor
  · intro h P hP p hp q hq
    have h' : E.Eqv (RankedTerm.subst θ (M.item (π.symm (π p))).arg)
        (RankedTerm.subst θ (M.item (π.symm (π q))).arg) :=
      h _ (Finset.mem_image_of_mem _ hP) (π p) (Sym2.mem_map.2 ⟨p, hp, rfl⟩) (π q)
        (Sym2.mem_map.2 ⟨q, hq, rfl⟩)
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  · intro h P' hP' p hp q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨p', hp', rfl⟩ := Sym2.mem_map.1 hp
    obtain ⟨q', hq', rfl⟩ := Sym2.mem_map.1 hq
    show E.Eqv (RankedTerm.subst θ (M.item (π.symm (π p'))).arg)
      (RankedTerm.subst θ (M.item (π.symm (π q'))).arg)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h P hP p' hp' q' hq'

/-- Along pairs on its positions, a list side by side with another has the unifiers of the list. -/
theorem unifiesPairs_glue_iff {M M' : RankedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hN : pairSupport N ⊆ M.positions) {θ : ℕ → RankedTerm Symbol} :
    E.UnifiesPairs (M.glue M') N θ ↔ E.UnifiesPairs M N θ := by
  refine forall₂_congr fun P hP => forall₂_congr fun p hp => forall₂_congr fun q hq => ?_
  rw [item_glue_of_mem (L' := M') (hN (mem_pairSupport.2 ⟨P, hP, hp⟩)),
    item_glue_of_mem (L' := M') (hN (mem_pairSupport.2 ⟨P, hP, hq⟩))]

/-- The unifiers along a union of pairs are those along both parts. -/
theorem unifiesPairs_union_iff {M : RankedList Symbol Pos} {N N' : Finset (Sym2 Pos)}
    {θ : ℕ → RankedTerm Symbol} :
    E.UnifiesPairs M (N ∪ N') θ ↔ E.UnifiesPairs M N θ ∧ E.UnifiesPairs M N' θ := by
  constructor
  · intro h
    exact ⟨fun P hP => h P (Finset.mem_union_left _ hP),
      fun P hP => h P (Finset.mem_union_right _ hP)⟩
  · rintro ⟨h, h'⟩ P hP
    rcases Finset.mem_union.1 hP with hP | hP
    · exact h P hP
    · exact h' P hP

end RankedList

namespace EquationalTheory

variable [DecidableEq Pos]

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

/-! ## The axioms, on configurations -/

namespace RankedConfiguration

/-- Equal lists have equal configurations. -/
theorem mk_congr {L L' : RankedList Symbol Pos} (h : L = L') (hL : L.Ranked ar)
    (hL' : L'.Ranked ar) : (mk L hL : RankedConfiguration E Pos) = mk L' hL' := by
  subst h
  rfl

/-- `[Lθ]` for a class of substitutions is `[Lθ]` for the representative of the class. -/
theorem instClass_eq_inst_out {L : RankedList Symbol Pos} (hL : L.Ranked ar) {V : Finset ℕ}
    (hV : L.vars ⊆ V) (c : E.RenamingClass V) : instClass L hL hV c = inst L hL (Quot.out c) :=
  (congrArg (instClass L hL hV) (Quot.out_eq c)).symm

variable [DecidableEq Pos]

/-- **(C1)**: every configuration of a contraction has the types of the configuration at its
positions. -/
theorem typ_of_mem_indicatorContract {C D : RankedConfiguration E Pos} {N : Finset (Sym2 Pos)}
    (hD : D ∈ (indicatorContract E k C N).support) {p : Pos} (hp : p ∈ D.positions) :
    D.typ p = C.typ p := by
  classical
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hD)
  have hp' : p ∈ (Quotient.out C).1.positions \ pairSupport N := by
    rw [positions_instClass, RankedList.positions_sdiff] at hp
    exact hp
  rw [typ_instClass, typ_mk_of_mem (L := (Quotient.out C).1.sdiff (pairSupport N)) hp']
  conv_rhs => rw [← mk_out C]
  rw [typ_mk_of_mem (Finset.mem_sdiff.1 hp').1]
  rfl

/-- **(C4)**, the empty matching: `C/∅ = C`. -/
theorem indicatorContract_empty (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) (C : RankedConfiguration E Pos) :
    indicatorContract E k C ∅ = Finsupp.single C 1 := by
  induction C using ind with
  | h M hM =>
    have h0 : pairSupport (∅ : Finset (Sym2 Pos)) ⊆ M.positions := by
      rw [pairSupport_empty]
      exact Finset.empty_subset _
    rw [indicatorContract_mk hE h3 hF hc hM h0 (V := M.vars) Finset.Subset.rfl]
    unfold RankedList.indicatorContract
    have hset : E.SolPairs M.vars M ∅ = Set.univ :=
      Set.eq_univ_of_forall fun _ P hP => absurd hP (Finset.notMem_empty P)
    rw [hset, EquationalTheory.indicatorComb_univ hE hc, Finsupp.mapDomain_single]
    refine congrArg (fun D => Finsupp.single D (1 : k)) ?_
    rw [instClass_mk, inst_id]
    exact mk_eq_mk_of_eqOn
      (by rw [RankedList.positions_sdiff, pairSupport_empty, Finset.sdiff_empty]) fun _ _ => rfl

/-- **(C2)**: `(πC)/(πN) = π(C/N)`. -/
theorem indicatorContract_smul (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) (π : Equiv.Perm Pos)
    {C : RankedConfiguration E Pos} {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ C.positions) :
    indicatorContract E k (π • C) (N.image (Sym2.map π)) =
      (indicatorContract E k C N).mapDomain (π • ·) := by
  induction C using ind with
  | h M hM =>
    change pairSupport N ⊆ M.positions at hN
    have hNπ : pairSupport (N.image (Sym2.map π)) ⊆ (M.transport π).positions := by
      rw [pairSupport_image_map]
      exact Finset.map_subset_map.2 hN
    rw [smul_mk, indicatorContract_mk hE h3 hF hc (hM.transport π) hNπ (V := M.vars)
      (fun x hx => by rwa [RankedList.vars_transport] at hx),
      indicatorContract_mk hE h3 hF hc hM hN (V := M.vars) Finset.Subset.rfl]
    unfold RankedList.indicatorContract
    have hsol : E.SolPairs M.vars (M.transport π) (N.image (Sym2.map π)) =
        E.SolPairs M.vars M N :=
      Set.ext fun _ => RankedList.unifiesPairs_transport_iff π
    rw [hsol, ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_congr rfl fun c _ => ?_
    induction c using Quot.ind with
    | mk θ =>
      show mk _ _ = π • mk _ _
      rw [smul_mk]
      refine mk_eq_mk_of_eqOn ?_ fun _ _ => rfl
      show M.positions.map π.toEmbedding \ pairSupport (N.image (Sym2.map π)) =
        (M.positions \ pairSupport N).map π.toEmbedding
      rw [pairSupport_image_map, Finset.map_sdiff]

/-- **(C3)**: `(C C')/N = (C/N) C'` for configurations on disjoint positions and pairs `N` on the
positions of `C`. -/
theorem indicatorContract_mul (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {C C' : RankedConfiguration E Pos}
    (hdisj : Disjoint C.positions C'.positions) {N : Finset (Sym2 Pos)}
    (hN : pairSupport N ⊆ C.positions) :
    indicatorContract E k (C * C') N = (indicatorContract E k C N).mapDomain (· * C') := by
  induction C using ind with
  | h M hM =>
  induction C' using ind with
  | h M₀ hM₀ =>
  obtain ⟨M', hM', hq, happ⟩ := exists_apart (E := E) M hM₀
  rw [← hq] at hdisj ⊢
  change Disjoint M.positions M'.positions at hdisj
  change pairSupport N ⊆ M.positions at hN
  have hNg : pairSupport N ⊆ (M.glue M').positions := hN.trans Finset.subset_union_left
  have hVW : Disjoint M.vars M'.vars := happ
  rw [mk_mul_mk_of_apart happ,
    indicatorContract_mk hE h3 hF hc (hM.glue hM') hNg (RankedList.vars_glue_subset M M'),
    indicatorContract_mk hE h3 hF hc hM hN (V := M.vars) Finset.Subset.rfl]
  unfold RankedList.indicatorContract
  have hset : E.SolPairs (M.vars ∪ M'.vars) (M.glue M') N =
      {η | Finset.restrict₂ (π := fun _ => E.Ground) Finset.subset_union_left η ∈
        E.SolPairs M.vars M N} := by
    rw [← EquationalTheory.solPairs_union hN Finset.Subset.rfl]
    exact Set.ext fun _ => RankedList.unifiesPairs_glue_iff hN
  rw [hset, EquationalTheory.indicatorComb_extend hE hc hVW
    (EquationalTheory.exists_chiComb_solPairs hE h3 hF hM Finset.Subset.rfl hN),
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr rfl fun c _ => ?_
  induction c using Quot.ind with
  | mk θ =>
    show inst ((M.glue M').sdiff (pairSupport N)) ((hM.glue hM').sdiff _)
        (θ.extendId M'.vars) = inst (M.sdiff (pairSupport N)) (hM.sdiff _) θ * mk M' hM'
    have h1 : (inst (M.sdiff (pairSupport N)) (hM.sdiff _) (θ.extendId M'.vars) :
        RankedConfiguration E Pos) = inst (M.sdiff (pairSupport N)) (hM.sdiff _) θ :=
      RankedList.instClass_extendClass (hM.sdiff _) hVW (M.vars_sdiff_subset _)
        ((M.vars_sdiff_subset _).trans Finset.subset_union_left) (Quot.mk _ θ)
    have happ' : ((M.sdiff (pairSupport N)).subst (θ.extendId M'.vars)).Apart M' := by
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨y, hy, hzy⟩ := RankedList.mem_vars_subst.1 hz
      have hyW : y ∉ M'.vars := Finset.disjoint_left.1 hVW (M.vars_sdiff_subset _ hy)
      rw [RankedSubst.extendId_of_notMem θ hyW, RankedTerm.mem_vars_subst] at hzy
      obtain ⟨w, -, hzw⟩ := hzy
      rw [vars_var, Finset.mem_singleton] at hzw
      exact shift_notMem _ w (hzw ▸ hz')
    rw [← h1]
    refine Eq.trans ?_ (mk_mul_mk_of_apart happ').symm
    refine (mk_eq_mk_of_eqOn ?_ fun p hp => ?_).symm
    · show (M.positions \ pairSupport N) ∪ M'.positions =
        (M.positions ∪ M'.positions) \ pairSupport N
      rw [Finset.union_sdiff_distrib,
        Finset.sdiff_eq_self_of_disjoint (hdisj.mono_left hN).symm]
    · rcases Finset.mem_union.1 hp with hp | hp
      · rw [RankedList.item_glue_of_mem
          (L := (M.sdiff (pairSupport N)).subst (θ.extendId M'.vars)) (L' := M') hp]
        show (⟨((M.glue M').item p).head, RankedTerm.subst _ ((M.glue M').item p).arg⟩ :
          RankedItem Symbol) = ⟨(M.item p).head, RankedTerm.subst _ (M.item p).arg⟩
        rw [RankedList.item_glue_of_mem (L := M) (L' := M') (Finset.mem_sdiff.1 hp).1]
      · have hpM : p ∉ M.positions := Finset.disjoint_right.1 hdisj hp
        rw [RankedList.item_glue_of_not_mem
          (L := (M.sdiff (pairSupport N)).subst (θ.extendId M'.vars)) (L' := M')
          fun h => hpM (Finset.mem_sdiff.1 h).1]
        show (⟨((M.glue M').item p).head, RankedTerm.subst _ ((M.glue M').item p).arg⟩ :
          RankedItem Symbol) = M'.item p
        rw [RankedList.item_glue_of_not_mem (L := M) (L' := M') hpM,
          RankedTerm.subst_congr (τ := RankedTerm.var) fun x hx =>
            RankedSubst.extendId_of_mem θ (RankedList.vars_subset hp hx),
          RankedTerm.subst_var_self]

/-- **(C4)**: `C/(N ∪ N') = (C/N)/N'` for sets of pairs `N` and `N'` on disjoint positions of
`C`. -/
theorem indicatorContract_union (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {C : RankedConfiguration E Pos}
    {N N' : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ C.positions)
    (hN' : pairSupport N' ⊆ C.positions) (hNN' : Disjoint (pairSupport N) (pairSupport N')) :
    indicatorContract E k C (N ∪ N') =
      (indicatorContract E k C N).sum fun D a => a • indicatorContract E k D N' := by
  classical
  induction C using ind with
  | h M hM =>
  change pairSupport N ⊆ M.positions at hN
  change pairSupport N' ⊆ M.positions at hN'
  have hU : pairSupport (N ∪ N') ⊆ M.positions := by
    rw [pairSupport_union]
    exact Finset.union_subset hN hN'
  have hN'S : pairSupport N' ⊆ (M.sdiff (pairSupport N)).positions := fun p hp =>
    Finset.mem_sdiff.2 ⟨hN' hp, Finset.disjoint_right.1 hNN' hp⟩
  rw [indicatorContract_mk hE h3 hF hc hM hU (V := M.vars) Finset.Subset.rfl,
    indicatorContract_mk hE h3 hF hc hM hN (V := M.vars) Finset.Subset.rfl]
  unfold RankedList.indicatorContract
  rw [Finsupp.sum_mapDomain_index (h := fun D a => a • indicatorContract E k D N')
    (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _)]
  have hMc : ∀ c : E.RenamingClass M.vars,
      ((M.sdiff (pairSupport N)).subst (Quot.out c).toFun).Ranked ar := fun c =>
    (hM.sdiff _).subst (Quot.out c).respectsArity
  have hVc : ∀ c : E.RenamingClass M.vars,
      ((M.sdiff (pairSupport N)).subst (Quot.out c).toFun).vars ⊆
        newVars M.vars (Quot.out c).toFun :=
    fun c z hz => by
      obtain ⟨y, hy, hz⟩ := RankedList.mem_vars_subst.1 hz
      exact mem_newVars.2 ⟨y, M.vars_sdiff_subset _ hy, hz⟩
  have hRχ : ∀ η, E.chiComb k M.vars (E.indicatorComb k M.vars (E.SolPairs M.vars M N)) η =
      (E.SolPairs M.vars M N).indicator 1 η :=
    EquationalTheory.chiComb_indicatorComb
      (EquationalTheory.exists_chiComb_solPairs hE h3 hF hM Finset.Subset.rfl hN)
  have hUχ : ∀ c ∈ (E.indicatorComb k M.vars (E.SolPairs M.vars M N)).support, ∀ η γ,
      E.Factorises M.vars (Quot.out c) η γ →
        E.chiComb k _ (E.indicatorComb k (newVars M.vars (Quot.out c).toFun)
          (E.SolPairs (newVars M.vars (Quot.out c).toFun) ((M.sdiff (pairSupport N)).subst
            (Quot.out c).toFun) N')) γ = (E.SolPairs M.vars M N').indicator 1 η := by
    intro c _ η γ hγ
    rw [EquationalTheory.chiComb_indicatorComb
      (EquationalTheory.exists_chiComb_solPairs hE h3 hF (hMc c) (hVc c) hN'S) γ]
    refine EquationalTheory.indicator_one_congr ?_
    rw [EquationalTheory.solPairs_eq_sol, EquationalTheory.solPairs_eq_sol,
      RankedList.equations_subst]
    exact EquationalTheory.mem_sol_substEquations_iff hγ fun e he =>
      ⟨((RankedList.vars_equations_subset hN') e he).1,
        ((RankedList.vars_equations_subset hN') e he).2⟩
  have hkey : E.indicatorComb k M.vars (E.SolPairs M.vars M (N ∪ N')) =
      ∑ c ∈ (E.indicatorComb k M.vars (E.SolPairs M.vars M N)).support,
        (E.indicatorComb k M.vars (E.SolPairs M.vars M N)) c •
          (E.indicatorComb k (newVars M.vars (Quot.out c).toFun)
            (E.SolPairs (newVars M.vars (Quot.out c).toFun)
              ((M.sdiff (pairSupport N)).subst (Quot.out c).toFun) N')).mapDomain
            fun d => Quot.mk (E.Renaming M.vars) ((Quot.out c).andThen (Quot.out d)) := by
    refine (EquationalTheory.eq_indicatorComb hc fun η => ?_).symm
    have hset : E.SolPairs M.vars M N ∩ E.SolPairs M.vars M N' =
        E.SolPairs M.vars M (N ∪ N') :=
      Set.ext fun _ => RankedList.unifiesPairs_union_iff.symm
    rw [EquationalTheory.chiComb_compose (B := E.SolPairs M.vars M N') hE h3 hRχ
      (fun c _ => Quot.out_eq c) _ (fun c _ d _ => Quot.out_eq d) hUχ η, hset]
  rw [hkey, Finsupp.mapDomain_finsetSum, Finsupp.sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp, instClass_eq_inst_out, inst,
    indicatorContract_mk hE h3 hF hc (hMc c) hN'S (hVc c)]
  refine congrArg (_ • ·) (Finsupp.mapDomain_congr rfl fun d _ => ?_)
  show inst (M.sdiff (pairSupport (N ∪ N'))) (hM.sdiff _)
    ((Quot.out c).andThen (Quot.out d)) = _
  rw [instClass_eq_inst_out]
  exact mk_congr (by
    rw [RankedList.sdiff_subst, RankedList.subst_subst, RankedList.sdiff_sdiff,
      pairSupport_union]
    rfl) _ _

/-- A contraction along one pair is a combination of `[Lθ]` for unifiers `θ` of the pair. -/
theorem exists_unifier_of_mem_indicatorContract (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {p q : Pos} (hp : p ∈ M.positions) (hq : q ∈ M.positions) {D : RankedConfiguration E Pos}
    (hD : D ∈ (indicatorContract E k (mk M hM) {s(p, q)}).support) :
    ∃ θ : RankedSubst ar, E.Eqv (subst θ (M.item p).arg) (subst θ (M.item q).arg) ∧
      D = inst (M.sdiff {p, q}) (hM.sdiff _) θ := by
  classical
  have hpos : pairSupport {s(p, q)} ⊆ M.positions := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)
  rw [indicatorContract_mk hE h3 hF hc hM hpos (V := M.vars) Finset.Subset.rfl] at hD
  obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hD)
  rw [EquationalTheory.solPairs_eq_sol] at hc'
  obtain ⟨θ, rfl, hθ⟩ := (EquationalTheory.indicatorComb_sol hE h3 hF hc
    (RankedList.respectsArity_equations hM hpos)
    (fun e he => RankedList.vars_equations_subset hpos e he)).1 _ hc'
  refine ⟨θ, RankedList.unifiesPairs_singleton_iff.1 (RankedList.unifies_equations_iff.1 hθ), ?_⟩
  exact RankedList.instClass_congr
    (congrArg M.sdiff (by rw [pairSupport_singleton, Sym2.toFinset_mk_eq])) _ (hM.sdiff _) _
    (M.vars_sdiff_subset _) (Quot.mk _ θ)

/-- **(H1)**: a pair `x`, `t`, with `x` not in `t`, contracts to `[L{x ↦ t}]`. -/
theorem indicatorContract_eliminates (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {p q : Pos} {s : Sign} {a : Symbol} {x : ℕ} {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (hp : p ∈ M.positions) (hq : q ∈ M.positions)
    (hip : M.item p = ⟨some (s, a), .var x⟩) (hiq : M.item q = ⟨some (s.flip, a), t⟩)
    (hxt : x ∉ RankedTerm.vars t) :
    indicatorContract E k (mk M hM) {s(p, q)} =
      Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _) (RankedSubst.single x t ht)) 1 := by
  have hpos : pairSupport {s(p, q)} ⊆ M.positions := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)
  rw [indicatorContract_mk hE h3 hF hc hM hpos (V := M.vars) Finset.Subset.rfl]
  unfold RankedList.indicatorContract
  have hset : E.SolPairs M.vars M {s(p, q)} = {η | E.Eqv (E.rep η x) (subst (E.rep η) t)} := by
    ext η
    refine RankedList.unifiesPairs_singleton_iff.trans ?_
    rw [hip, hiq]
    show E.Eqv (subst (E.rep η) (.var x)) (subst (E.rep η) t) ↔
      E.Eqv (E.rep η x) (subst (E.rep η) t)
    rw [subst_var]
  have hxV : x ∈ M.vars := RankedList.vars_subset hp (by rw [hip]; simp)
  have htV : RankedTerm.vars t ⊆ M.vars.erase x := fun z hz =>
    Finset.mem_erase.2 ⟨fun h => hxt (h ▸ hz), RankedList.vars_subset hq (by rw [hiq]; exact hz)⟩
  rw [hset, EquationalTheory.indicatorComb_single hE hc hxV ht htV, Finsupp.mapDomain_single]
  refine congrArg (fun D => Finsupp.single D (1 : k)) ?_
  exact RankedList.instClass_congr
    (congrArg M.sdiff (by rw [pairSupport_singleton, Sym2.toFinset_mk_eq])) _ (hM.sdiff _) _
    (M.vars_sdiff_subset _) _

/-- **(H2)**: a pair `x`, `x` contracts to `[L]`. -/
theorem indicatorContract_deletes (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {p q : Pos} (hp : p ∈ M.positions) (hq : q ∈ M.positions)
    (hpq : (M.item p).arg = (M.item q).arg) :
    indicatorContract E k (mk M hM) {s(p, q)} =
      Finsupp.single (mk (M.sdiff {p, q}) (hM.sdiff _)) 1 := by
  have hpos : pairSupport {s(p, q)} ⊆ M.positions := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)
  rw [indicatorContract_mk hE h3 hF hc hM hpos (V := M.vars) Finset.Subset.rfl]
  unfold RankedList.indicatorContract
  have hset : E.SolPairs M.vars M {s(p, q)} = Set.univ :=
    Set.eq_univ_of_forall fun η => RankedList.unifiesPairs_singleton_iff.2 (by
      rw [hpq]
      exact EquationalTheory.Eqv.refl _)
  rw [hset, EquationalTheory.indicatorComb_univ hE hc, Finsupp.mapDomain_single]
  refine congrArg (fun D => Finsupp.single D (1 : k)) ?_
  rw [instClass_mk, inst_id]
  exact mk_congr (congrArg M.sdiff (by rw [pairSupport_singleton, Sym2.toFinset_mk_eq])) _ _

end RankedConfiguration

/-! ## The axioms of the indicator system -/

namespace LinearContractionSystem

variable [DecidableEq Pos]

/-- The indicator system has the types of ranked lists exactly. -/
theorem indicatorSystem_exact : OnRankedLists.Exact (indicatorSystem E k Pos) where
  positions_eq _ := rfl
  typ_eq _ _ _ := rfl
  mul_eq _ _ _ := rfl
  compl_heads s a := ⟨s, a, rfl, rfl⟩
  compl_iff _ _ := Iff.rfl

/-- **(C1)** for the indicator system. -/
theorem indicatorSystem_typesKept : (indicatorSystem E k Pos).TypesKept :=
  fun _ _ _ _ hD _ hp => RankedConfiguration.typ_of_mem_indicatorContract hD hp

/-- **(C2)** for the indicator system. -/
theorem indicatorSystem_natural (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) : (indicatorSystem E k Pos).Natural :=
  fun π _ _ hN =>
    RankedConfiguration.indicatorContract_smul hE h3 hF hc π (IsMatchingOf.pairSupport_subset hN)

/-- **(C3)** for the indicator system. -/
theorem indicatorSystem_local (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) : (indicatorSystem E k Pos).Local :=
  fun _ _ _ hd hN =>
    RankedConfiguration.indicatorContract_mul hE h3 hF hc hd (IsMatchingOf.pairSupport_subset hN)

/-- **(C4)** for the indicator system. -/
theorem indicatorSystem_staged (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) : (indicatorSystem E k Pos).Staged := by
  refine ⟨RankedConfiguration.indicatorContract_empty hE h3 hF hc, fun _ N N' hdisj hN => ?_⟩
  have hsub := IsMatchingOf.pairSupport_subset hN
  rw [pairSupport_union] at hsub
  exact RankedConfiguration.indicatorContract_union hE h3 hF hc
    (Finset.union_subset_left hsub) (Finset.union_subset_right hsub)
    (disjoint_pairSupport_of_isMatchingOf hdisj hN)

/-- The indicator system contracts by unifiers. -/
theorem indicatorSystem_contractsByUnifiers (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) :
    (indicatorSystem E k Pos).ContractsByUnifiers := fun _ hM p q hpq _ hD =>
  RankedConfiguration.exists_unifier_of_mem_indicatorContract hE h3 hF hc hM
    (hpq.2.1 p (Sym2.mem_mk_left p q)) (hpq.2.1 q (Sym2.mem_mk_right p q)) hD

/-- **(H1)** for the indicator system. -/
theorem indicatorSystem_eliminatesRanked (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) :
    (indicatorSystem E k Pos).EliminatesRanked :=
  fun _ hM _ _ _ _ _ _ ht hp hq _ hip hiq hxt =>
    RankedConfiguration.indicatorContract_eliminates hE h3 hF hc hM ht hp hq hip hiq hxt

/-- **(H2)** for the indicator system. -/
theorem indicatorSystem_deletesRanked (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) :
    (indicatorSystem E k Pos).DeletesRanked :=
  fun _ hM _ _ _ _ _ hp hq _ hip hiq =>
    RankedConfiguration.indicatorContract_deletes hE h3 hF hc hM hp hq (by rw [hip, hiq])

/-- The indicator system contracts by every indicator rule. -/
theorem indicatorSystem_contractsByRule (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) {R : E.Rule k} (hR : R.IsIndicatorRule) :
    (indicatorSystem E k Pos).ContractsByRule R := by
  intro M hM p q hpq V hV
  have hp : p ∈ M.positions := hpq.2.1 p (Sym2.mem_mk_left p q)
  have hq : q ∈ M.positions := hpq.2.1 q (Sym2.mem_mk_right p q)
  have hpos : pairSupport {s(p, q)} ⊆ M.positions := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)
  have heq : IsEquationOn ar V (M.item p).arg (M.item q).arg :=
    ⟨hM p hp, hM q hq, (RankedList.vars_subset hp).trans hV,
      (RankedList.vars_subset hq).trans hV⟩
  show RankedConfiguration.indicatorContract E k (RankedConfiguration.mk M hM) {s(p, q)} = _
  rw [RankedConfiguration.indicatorContract_mk hE h3 hF hc hM hpos hV]
  unfold RankedList.indicatorContract EquationalTheory.Rule.contractPair
  have hset : E.SolPairs V M {s(p, q)} = E.Sol V [((M.item p).arg, (M.item q).arg)] :=
    Set.ext fun _ => RankedList.unifiesPairs_singleton_iff.trans
      ⟨fun h e he => by rw [List.mem_singleton.1 he]; exact h,
        fun h => h _ (List.mem_singleton_self _)⟩
  rw [hset, ← EquationalTheory.eq_indicatorComb hc (hR heq).2]
  exact Finsupp.mapDomain_congr rfl fun c _ => RankedList.instClass_congr
    (congrArg M.sdiff (by rw [pairSupport_singleton, Sym2.toFinset_mk_eq])) _ (hM.sdiff _) _ _ c

/-- **(R)** for the indicator system, with two positions at least. -/
theorem indicatorSystem_realised [Nontrivial Pos] (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (hF : E.PropertyF k) (hc : E.CountFaithful k) : (indicatorSystem E k Pos).Realised := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Pos
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · refine ⟨RankedConfiguration.mk (⟨{p}, fun _ => ⟨a, .var 0⟩⟩ : RankedList Symbol Pos)
      fun _ _ => trivial, p, rfl, ?_⟩
    exact typ_mk_of_mem (E := E) (Finset.mem_singleton_self p)
  · obtain ⟨s, f, rfl, rfl⟩ := hab
    let M : RankedList Symbol Pos :=
      ⟨{p, q}, fun r => if r = p then ⟨some (s, f), .var 0⟩ else ⟨some (s.flip, f), .var 0⟩⟩
    have hM : M.Ranked ar := fun r _ => by
      by_cases h : r = p
      · simp only [M, h, ↓reduceIte]
        trivial
      · simp only [M, h, ↓reduceIte]
        trivial
    have hp : p ∈ M.positions := Finset.mem_insert_self p {q}
    have hq : q ∈ M.positions := Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    refine ⟨RankedConfiguration.mk M hM, p, q, hpq, rfl, ?_, ?_, ?_⟩
    · show (RankedConfiguration.mk M hM : RankedConfiguration E Pos).typ p = _
      rw [typ_mk_of_mem hp]
      simp only [M, ↓reduceIte]
    · show (RankedConfiguration.mk M hM : RankedConfiguration E Pos).typ q = _
      rw [typ_mk_of_mem hq]
      simp only [M, hpq.symm, ↓reduceIte]
    · show RankedConfiguration.indicatorContract E k (RankedConfiguration.mk M hM) {s(p, q)} ≠ 0
      rw [RankedConfiguration.indicatorContract_deletes hE h3 hF hc hM hp hq (by
        simp only [M, hpq.symm, ↓reduceIte])]
      exact Finsupp.single_ne_zero.2 one_ne_zero

end LinearContractionSystem

end Contraction
