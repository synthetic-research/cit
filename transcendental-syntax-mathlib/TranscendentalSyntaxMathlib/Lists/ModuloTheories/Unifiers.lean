import TranscendentalSyntaxMathlib.Lists.ModuloTheories.Configurations
import TranscendentalSyntaxMathlib.EquationalTheories.Elimination
import TranscendentalSyntaxMathlib.ContractionSystems.ContractionSystem

/-!
# Contraction by unifiers

Paper II (Algebra) at main c21fa109, Section 3.6, Definition 3.41 (ALG-191), with the conditions
(H1) and (H2) of Remark 3.21 (ALG-124), for a linear contraction system (Definition 3.1, ALG-013)
on the configurations of ranked lists modulo an equational theory `E`:

* `OnRankedLists`: the system has the types, configurations, transports and products of ranked
  lists modulo `E`: its configurations are `RankedConfiguration E Pos`, with their transports; its
  positions, types and products are theirs; and the heads `a^s` and `a^{s̄}` of two literals of one
  symbol with opposite signs are complementary (`OnRankedLists.isPair`).
* `ContractsByUnifiers`: the system *contracts by unifiers* when it contracts the configuration of
  each ranked list along each pair to a finite combination of the configurations `[Lθ]`, for
  unifiers `θ` of the equation of the pair, with `L` the list of the other positions; the
  coefficients may read the whole list. This is stated on the support of the contraction: each of
  its configurations is such an `[Lθ]`. Substitutions map every variable to a ranked term, and are
  read on the variables of the list.
* `EliminatesRanked` and `DeletesRanked`: (H1) and (H2) of Remark 3.21. The configuration of a
  ranked list contracts along a pair whose literals have the arguments `x` and `t`, a variable and
  a ranked term without `x`, to `[L{x ↦ t}]`, and along a pair whose literals both have the
  argument `x` to `[L]`. The names `Eliminates` and `Deletes` are those of (H1) and (H2) on
  commutative lists (`Lists/ConfigurationAlgebra/NoStagedContraction.lean`).
* `exists_inst_of_mem_support`: under (C4), every configuration of the contraction of `[M]` along a
  matching `N` is `[Lθ]`, for the list `L` of the positions of `M` outside the pairs of `N` and a
  substitution `θ` that unifies the equations of all the pairs of `N`
  (`EquationalTheory.UnifiesPairs`). The proof of Lemma A.13 (ALG-203) reads the contraction so,
  "reached by contracting the pairs one at a time".

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `flip`; from
`Sources/RankedTerms.lean`, `RankedTerm` with `var`, `subst`, and `RespectsArity`. From this
package: from `ContractionSystems/ContractionSystem.lean`, `LinearContractionSystem` with
`Compl`, `positions`, `typ`, `mul`, `contract`, `IsPair`, `IsMatching` with `IsMatching.subset`,
and `Staged`, and `pairSupport` with `mem_pairSupport`; from `EquationalTheories/Terms.lean`,
`vars`; from `EquationalTheories/Theories.lean`, `EquationalTheory`, `Eqv` with `Eqv.refl` and
`Eqv.symm`, and `eqv_subst`; from `EquationalTheories/Substitutions.lean`, `RankedSubst` with
`id`, `respectsArity` and `andThen`; from `EquationalTheories/Elimination.lean`,
`RankedSubst.single` and `RankedSubst.subst_andThen`; from `RankedLists.lean`, `RankedItem` with
`head` and `arg`, and `RankedList` with `positions`, `item`, `sdiff`, `positions_subst`,
`positions_sdiff`, and `Ranked` with `Ranked.sdiff`; from `Configurations.lean`,
`RankedConfiguration` with `mk`, `mk_eq_mk_of_eqOn`, `positions` with `positions_mk`, `typ` with
`typ_mk_of_mem`, and `inst` with `inst_id`, `positions_inst` and `typ_inst`.

From Mathlib, the main notions only: `Finsupp.support_sum`, `Finsupp.support_smul`,
`Sym2.inductionOn` and `Finset.induction_on`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {ar : Symbol → ℕ}
  {E : EquationalTheory Symbol ar} {Pos : Type v}

namespace EquationalTheory

variable (E)

/-- `θ` unifies the equations of the pairs of `N` on the list `M`: for each pair, the arguments of
its two positions are equal modulo `E` under `θ`. -/
def UnifiesPairs (M : RankedList Symbol Pos) (N : Finset (Sym2 Pos)) (θ : ℕ → RankedTerm Symbol) :
    Prop :=
  ∀ P ∈ N, ∀ p ∈ P, ∀ q ∈ P, E.Eqv (subst θ (M.item p).arg) (subst θ (M.item q).arg)

end EquationalTheory

namespace LinearContractionSystem

variable [DecidableEq Pos]
  (K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos))

/-- `K` has the types, configurations, transports and products of ranked lists modulo `E` (Paper II
at main c21fa109, Definition 3.41, ALG-191): its configurations are those of
`RankedConfiguration E Pos`, with their transports; its positions, its types at the positions and
its products of configurations with disjoint positions are theirs; and the heads `a^s` and
`a^{s̄}` of two literals of one symbol with opposite signs are complementary. -/
structure OnRankedLists : Prop where
  /-- The positions of a configuration are those of its lists. -/
  positions_eq : ∀ C, K.positions C = C.positions
  /-- The type at a position of a configuration is the head of the item there. -/
  typ_eq : ∀ C, ∀ p ∈ C.positions, K.typ C p = C.typ p
  /-- The product of two configurations with disjoint positions is their lists side by side, after
  renaming apart. -/
  mul_eq : ∀ C C', Disjoint C.positions C'.positions → K.mul C C' = C * C'
  /-- The heads `a^s` and `a^{s̄}` of two literals of one symbol with opposite signs are
  complementary. -/
  compl_heads : ∀ (s : Sign) (a : Symbol), K.Compl (some (s, a)) (some (s.flip, a))

/-- `K` *contracts by unifiers* (Paper II at main c21fa109, Definition 3.41, ALG-191): it contracts
the configuration of each ranked list `M` along each pair `{p, q}` to a finite combination of
configurations `[Lθ]`, for substitutions `θ` that unify the arguments of the pair modulo `E`, with
`L` the list of the other positions. The coefficients may depend on the whole list. -/
def ContractsByUnifiers : Prop :=
  ∀ ⦃M : RankedList Symbol Pos⦄ (hM : M.Ranked ar) ⦃p q : Pos⦄,
    K.IsPair (RankedConfiguration.mk M hM) s(p, q) →
    ∀ D ∈ (K.contract (RankedConfiguration.mk M hM) {s(p, q)}).support, ∃ θ : RankedSubst ar,
      E.Eqv (subst θ (M.item p).arg) (subst θ (M.item q).arg) ∧
        D = inst (M.sdiff {p, q}) (hM.sdiff _) θ

/-- **(H1)** of Remark 3.21 (Paper II at main c21fa109, ALG-124), for ranked lists modulo `E`: the
configuration of a ranked list contracts along a pair whose literals have the arguments `x` and `t`,
a variable and a ranked term without `x`, to `[L{x ↦ t}]`, with `L` the list of the other
positions. -/
def EliminatesRanked : Prop :=
  ∀ ⦃M : RankedList Symbol Pos⦄ (hM : M.Ranked ar) ⦃p q : Pos⦄ ⦃s : Sign⦄ ⦃a : Symbol⦄ ⦃x : ℕ⦄
    ⦃t : RankedTerm Symbol⦄ (ht : RespectsArity ar t), p ∈ M.positions → q ∈ M.positions → p ≠ q →
    M.item p = ⟨some (s, a), .var x⟩ → M.item q = ⟨some (s.flip, a), t⟩ →
    x ∉ RankedTerm.vars t →
    K.contract (RankedConfiguration.mk M hM) {s(p, q)} =
      Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _) (RankedSubst.single x t ht)) 1

/-- **(H2)** of Remark 3.21 (Paper II at main c21fa109, ALG-124), for ranked lists modulo `E`: the
configuration of a ranked list contracts along a pair whose literals both have the argument `x`, a
variable, to the configuration of the list of the other positions. -/
def DeletesRanked : Prop :=
  ∀ ⦃M : RankedList Symbol Pos⦄ (hM : M.Ranked ar) ⦃p q : Pos⦄ ⦃s : Sign⦄ ⦃a : Symbol⦄ ⦃x : ℕ⦄,
    p ∈ M.positions → q ∈ M.positions → p ≠ q →
    M.item p = ⟨some (s, a), .var x⟩ → M.item q = ⟨some (s.flip, a), .var x⟩ →
    K.contract (RankedConfiguration.mk M hM) {s(p, q)} =
      Finsupp.single (RankedConfiguration.mk (M.sdiff {p, q}) (hM.sdiff _)) 1

variable {K}

/-- Two positions of a configuration with the types `a^s` and `a^{s̄}`, the heads of two literals
of one symbol with opposite signs, are a pair of it. -/
theorem OnRankedLists.isPair_of_typ (hK : K.OnRankedLists) {C : RankedConfiguration E Pos}
    {p q : Pos} {s : Sign} {a : Symbol} (hp : p ∈ K.positions C) (hq : q ∈ K.positions C)
    (hpq : p ≠ q) (htp : K.typ C p = some (s, a)) (htq : K.typ C q = some (s.flip, a)) :
    K.IsPair C s(p, q) := by
  refine ⟨Sym2.mk_isDiag_iff.not.2 hpq, fun r hr => ?_, fun r hr r' hr' hrr' => ?_⟩
  · rcases Sym2.mem_iff.1 hr with rfl | rfl <;> assumption
  · rcases Sym2.mem_iff.1 hr with rfl | rfl <;> rcases Sym2.mem_iff.1 hr' with rfl | rfl
    · exact absurd rfl hrr'
    · rw [htp, htq]
      exact hK.compl_heads s a
    · rw [htq, htp]
      simpa using hK.compl_heads s.flip a
    · exact absurd rfl hrr'

/-- Two literals of one symbol with opposite signs, at two positions of a ranked list, are a pair of
its configuration. -/
theorem OnRankedLists.isPair (hK : K.OnRankedLists) {M : RankedList Symbol Pos} {hM : M.Ranked ar}
    {p q : Pos} {s : Sign} {a : Symbol} (hp : p ∈ M.positions) (hq : q ∈ M.positions) (hpq : p ≠ q)
    (hip : (M.item p).head = some (s, a)) (hiq : (M.item q).head = some (s.flip, a)) :
    K.IsPair (RankedConfiguration.mk M hM) s(p, q) :=
  hK.isPair_of_typ (by rw [hK.positions_eq, positions_mk]; exact hp)
    (by rw [hK.positions_eq, positions_mk]; exact hq) hpq
    (by rw [hK.typ_eq _ _ hp, typ_mk_of_mem hp, hip])
    (by rw [hK.typ_eq _ _ hq, typ_mk_of_mem hq, hiq])

/-- A pair of a configuration `[M]` is a pair of every `[Lθ]`, for the list `L` of the positions of
`M` outside a set `S` of positions apart from the pair. -/
theorem OnRankedLists.isPair_inst (hK : K.OnRankedLists) {M : RankedList Symbol Pos}
    {hM : M.Ranked ar} {P : Sym2 Pos} (hP : K.IsPair (RankedConfiguration.mk M hM) P)
    {S : Finset Pos} (hPS : ∀ r ∈ P, r ∉ S) (θ : RankedSubst ar) :
    K.IsPair (inst (M.sdiff S) (hM.sdiff S) θ) P := by
  obtain ⟨hdiag, hpos, hcompl⟩ := hP
  have hmem : ∀ r ∈ P,
      r ∈ (inst (M.sdiff S) (hM.sdiff S) θ : RankedConfiguration E Pos).positions :=
    fun r hr => by
      have h := hpos r hr
      rw [hK.positions_eq, positions_mk] at h
      rw [positions_inst, RankedList.positions_sdiff]
      exact Finset.mem_sdiff.2 ⟨h, hPS r hr⟩
  have htyp : ∀ r ∈ P, K.typ (inst (M.sdiff S) (hM.sdiff S) θ) r =
      K.typ (RankedConfiguration.mk M hM) r := fun r hr => by
    have h := hpos r hr
    rw [hK.positions_eq, positions_mk] at h
    rw [hK.typ_eq _ _ (hmem r hr), hK.typ_eq _ _ (by rw [positions_mk]; exact h), typ_inst,
      typ_mk_of_mem (Finset.mem_sdiff.2 ⟨h, hPS r hr⟩), typ_mk_of_mem h]
    rfl
  refine ⟨hdiag, fun r hr => by rw [hK.positions_eq]; exact hmem r hr, fun r hr r' hr' hrr' => ?_⟩
  rw [htyp r hr, htyp r' hr']
  exact hcompl r hr r' hr' hrr'

/-- **Contraction along a matching, by unifiers.** Under (C4), every configuration of the
contraction of `[M]` along a matching `N` is `[Lθ]`, for the list `L` of the positions of `M`
outside the pairs of `N` and a substitution `θ` that unifies the equations of all the pairs of `N`:
the contraction is reached by contracting the pairs one at a time, each to configurations `[Lθ]`,
and the composite of the unifiers unifies every equation met. -/
theorem exists_inst_of_mem_support (hK : K.OnRankedLists) (hU : K.ContractsByUnifiers)
    (h4 : K.Staged) {M : RankedList Symbol Pos} (hM : M.Ranked ar) {N : Finset (Sym2 Pos)}
    (hN : K.IsMatching (RankedConfiguration.mk M hM) N) {D : RankedConfiguration E Pos}
    (hD : D ∈ (K.contract (RankedConfiguration.mk M hM) N).support) :
    ∃ θ : RankedSubst ar, E.UnifiesPairs M N θ ∧
      D = inst (M.sdiff (pairSupport N)) (hM.sdiff _) θ := by
  classical
  induction N using Finset.induction_on generalizing D with
  | empty =>
    rw [h4.1, Finsupp.mem_support_single] at hD
    refine ⟨RankedSubst.id, fun P hP => absurd hP (Finset.notMem_empty _), ?_⟩
    rw [hD.1, inst_id]
    exact mk_eq_mk_of_eqOn (by simp [pairSupport]) fun _ _ => rfl
  | insert P N₀ hP ih =>
    induction P using Sym2.inductionOn with
    | mk p q =>
    have hNeq : insert s(p, q) N₀ = N₀ ∪ {s(p, q)} := by
      rw [Finset.insert_eq, Finset.union_comm]
    have hN' : K.IsMatching (RankedConfiguration.mk M hM) (N₀ ∪ {s(p, q)}) := hNeq ▸ hN
    have hN₀ : K.IsMatching (RankedConfiguration.mk M hM) N₀ := hN'.subset Finset.subset_union_left
    rw [hNeq, h4.2 (Finset.disjoint_singleton_right.2 hP) hN'] at hD
    obtain ⟨D₀, hD₀, hD₁⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hD)
    have hD₁' := Finsupp.support_smul hD₁
    obtain ⟨θ₀, hθ₀, rfl⟩ := ih hN₀ hD₀
    -- the pair `{p, q}` is apart from the pairs of `N₀`
    have hapart : ∀ r ∈ s(p, q), r ∉ pairSupport N₀ := fun r hr hr' => by
      obtain ⟨Q, hQ, hrQ⟩ := mem_pairSupport.1 hr'
      have hne : s(p, q) ≠ Q := fun h => hP (h ▸ hQ)
      exact Finset.disjoint_left.1
        (hN'.2 _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Q
          (Finset.mem_union_left _ hQ) hne)
        (Sym2.mem_toFinset.2 hr) (Sym2.mem_toFinset.2 hrQ)
    have hpair := hK.isPair_inst (hN'.1 _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      hapart θ₀
    obtain ⟨θ₁, hθ₁, rfl⟩ := hU _ hpair _ hD₁'
    refine ⟨θ₀.andThen θ₁, fun Q hQ r hr r' hr' => ?_, ?_⟩
    · rw [RankedSubst.subst_andThen, RankedSubst.subst_andThen]
      rcases Finset.mem_insert.1 hQ with rfl | hQ
      · have hpq : E.Eqv (subst θ₁ (subst θ₀ (M.item p).arg))
            (subst θ₁ (subst θ₀ (M.item q).arg)) := hθ₁
        rcases Sym2.mem_iff.1 hr with rfl | rfl <;> rcases Sym2.mem_iff.1 hr' with rfl | rfl
        · exact EquationalTheory.Eqv.refl _
        · exact hpq
        · exact hpq.symm
        · exact EquationalTheory.Eqv.refl _
      · exact EquationalTheory.eqv_subst (hθ₀ Q hQ r hr r' hr') θ₁.respectsArity
    · refine mk_eq_mk_of_eqOn ?_ fun r _ => ?_
      · ext r
        simp only [RankedList.positions_subst, RankedList.positions_sdiff, Finset.mem_sdiff,
          mem_pairSupport, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, Sym2.mem_iff]
        constructor
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩
          exact ⟨h₁, fun h => h.elim h₃ h₂⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨⟨h₁, fun h => h₂ (Or.inr h)⟩, fun h => h₂ (Or.inl h)⟩
      · show (⟨(M.item r).head, subst (θ₀.andThen θ₁) (M.item r).arg⟩ : RankedItem Symbol) =
          ⟨(M.item r).head, subst θ₁ (subst θ₀ (M.item r).arg)⟩
        rw [RankedSubst.subst_andThen]

end LinearContractionSystem

end Contraction
