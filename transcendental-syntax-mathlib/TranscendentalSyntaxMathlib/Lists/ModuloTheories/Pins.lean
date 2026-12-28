import TranscendentalSyntaxMathlib.Lists.ModuloTheories.Unifiers

/-!
# Pins and half-pins

Paper II (Algebra) at main c21fa109, Appendix A: Lemma A.12 (*Pinning*, ALG-199) and Lemma A.13
(*Half-pins*, ALG-203), for a linear contraction system `K` with the types, configurations,
transports and products of ranked lists modulo `E` (`LinearContractionSystem.OnRankedLists`)
that contracts by unifiers (`Unifiers.lean`).

* `contract_pin`: Lemma A.12. A pair whose literals have ground arguments `g` and `g'` contracts to
  the configuration `[L]` of the other positions if `g =_E g'`, and to `0` otherwise. The second
  case, `contract_pin_of_not_eqv`, uses the contraction by unifiers alone. The first,
  `contract_pin_of_eqv`, uses (C4), (H1) and (H2), and holds for all arguments equal modulo `E`,
  ground or not.
* `contract_mul_halfPin`: the step of Lemma A.13 that deletes the pair of a half-pin `f^+(u)` and a
  literal `f^-(w)` in a product, by (H1).
* `contract_sdiff_halfPin`: for a list `L` with a half-pin at a position `r` outside a matching `N`,
  `[L without r]/N = δ([L]/N)`, for the deletion `δ` of `r`, extended linearly. It uses the
  contraction by unifiers, (C3), (C4) and (H1).
* `contract_eq_mapDomain_halfPin`: Lemma A.13(1), `C/N = δ(C_z/N)`, for the list `C_z` of `C` with
  a half-pin `f^+(z)` at a new position `r`; it holds for every symbol `f` and every variable `z`.
* `contract_mul_groundPin`: the step of Lemma A.13(2) that contracts the pair of a half-pin
  `f^+(u)` and a literal `f^-(κ)` in a product, `u` and `κ` ground, by Lemma A.12: it keeps the
  configuration without the half-pin if `u =_E κ`, and gives `0` otherwise.
* `contract_inst_sdiff_halfPin`: for a list `L` with a half-pin `f^+(z)` at a position `r` outside
  a matching `N`, with a ground argument at `r` in every configuration of `[L]/N` (`GroundAt`), and
  a ground term `κ`, `[(L without r){z ↦ κ}]/N` is the image under `δ` of the part of `[L]/N`
  whose argument at `r` is `κ` modulo `E` (`ArgEqvAt`). It uses the contraction by unifiers, (C3),
  (C4), (H1) and (H2), the last through Lemma A.12.
* `contract_inst_eq_mapDomain_halfPin`: Lemma A.13(2), the same for the list `C_z`, as `C` is `C_z`
  without `r`; it holds for every symbol `f` and every variable `z`.

Paper II takes a symbol that occurs nowhere in the list for the pair `Q` of Lemma A.12, and for the
half-pin and the pair `F` of Lemma A.13, and so asks for infinitely many symbols. Here a matching is
a set of pairs of positions, and new positions tell the added literals apart: they take any symbol,
and the lemmas ask for infinitely many positions (`[Infinite Pos]`) instead, to place them.

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `pos`, `neg` and `flip`; from
`Sources/RankedTerms.lean`, `RankedTerm` with `var`, `subst`, and `RespectsArity`. From this
package: from `ContractionSystems/ContractionSystem.lean`, `LinearContractionSystem` with
`positions`, `typ`, `mul` with `positions_mul`, `typ_mul_left` and `typ_mul_right`, `contract`,
`IsPair`, `IsMatching` with `isMatching_singleton`, `Local` and `Staged`, and `pairSupport` with
`mem_pairSupport`; from `EquationalTheories/Terms.lean`, `vars` with `vars_var`, `subst_congr`
and `subst_var_self`; from `EquationalTheories/Theories.lean`, `EquationalTheory`, and `Eqv` with
`Eqv.refl`, `Eqv.symm` and `Eqv.trans`; from `EquationalTheories/Elimination.lean`,
`RankedSubst.single` with `single_apply_self` and `subst_single_of_notMem`; from
`RankedLists.lean`, `RankedItem` with `head` and `arg`, and `RankedList` with `positions`,
`item`, `vars` with `vars_subset`, `bound` with `lt_bound`, `subst` with `positions_subst`,
`sdiff` with `positions_sdiff`, `extend` with `positions_extend`, `item_extend_self` and
`item_extend_of_ne`, `glue` with `positions_glue`, `item_glue_of_mem` and
`item_glue_of_not_mem`, `Apart`, and `Ranked` with `Ranked.sdiff`, `Ranked.extend` and
`Ranked.glue`; from `Configurations.lean`, `RankedConfiguration` with `mk`, `mk_eq_mk`,
`mk_eq_mk_of_eqv`, `mk_eq_mk_of_eqOn`, `mk_mul_mk_of_apart`, `positions` with `positions_mk`
and `positions_inst`, `typ` with `typ_mk_of_mem` and `typ_inst`, `sdiff` with `sdiff_mk`, and
`inst`; from `Unifiers.lean`, in
`LinearContractionSystem`, `OnRankedLists` with `OnRankedLists.positions_eq`,
`OnRankedLists.typ_eq`, `OnRankedLists.mul_eq`, `OnRankedLists.isPair` and
`OnRankedLists.isPair_of_typ`, `ContractsByUnifiers`, `EliminatesRanked`, `DeletesRanked` and
`exists_inst_of_mem_support`.

From Mathlib, the main notions only: `Infinite.exists_notMem_finset`, `Finsupp.sum_single_index`,
`Finsupp.sum_mapDomain_index`, `Finsupp.mapDomain` and `Finsupp.filter`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {ar : Symbol → ℕ}
  {E : EquationalTheory Symbol ar} {Pos : Type v}

/-- A term without variables is fixed by every substitution. -/
theorem subst_of_vars_eq_empty {g : RankedTerm Symbol} (hg : RankedTerm.vars g = ∅)
    (θ : ℕ → RankedTerm Symbol) : subst θ g = g := by
  conv_rhs => rw [← subst_var_self g]
  exact subst_congr fun x hx => absurd (hg ▸ hx) (Finset.notMem_empty x)

namespace RankedList

/-- The list with the one position `r`, holding the item `e`. -/
def single (r : Pos) (e : RankedItem Symbol) : RankedList Symbol Pos :=
  ⟨{r}, fun _ => e⟩

@[simp] theorem positions_single (r : Pos) (e : RankedItem Symbol) :
    (single r e).positions = {r} :=
  rfl

@[simp] theorem item_single (r p : Pos) (e : RankedItem Symbol) : (single r e).item p = e :=
  rfl

theorem vars_single (r : Pos) (e : RankedItem Symbol) :
    (single r e).vars = RankedTerm.vars e.arg := by
  simp only [vars, positions_single, item_single, Finset.singleton_biUnion]

theorem ranked_single (r : Pos) {e : RankedItem Symbol} (he : RespectsArity ar e.arg) :
    (single r e).Ranked ar :=
  fun _ _ => he

/-- The bound of a list is a variable that does not occur in it. -/
theorem bound_notMem_vars (L : RankedList Symbol Pos) : L.bound ∉ L.vars :=
  fun h => lt_irrefl _ (lt_bound h)

end RankedList

namespace LinearContractionSystem

section Matchings

variable {Sym Ty Conf : Type*} [DecidableEq Pos] [MulAction (Equiv.Perm Pos) Conf]
  {K : LinearContractionSystem k Sym Ty Pos Conf}

/-- A matching of a configuration is a matching of every configuration with its positions and more,
and its types on its positions. -/
theorem IsMatching.mono {C C' : Conf} {N : Finset (Sym2 Pos)} (h : K.IsMatching C N)
    (hpos : K.positions C ⊆ K.positions C')
    (htyp : ∀ p ∈ K.positions C, K.typ C' p = K.typ C p) : K.IsMatching C' N := by
  refine ⟨fun P hP => ?_, h.2⟩
  obtain ⟨hd, hm, hc⟩ := h.1 P hP
  refine ⟨hd, fun p hp => hpos (hm p hp), fun p hp q hq hpq => ?_⟩
  rw [htyp p (hm p hp), htyp q (hm q hq)]
  exact hc p hp q hq hpq

/-- A matching with one pair more, disjoint from its pairs. -/
theorem IsMatching.insert {C : Conf} {N : Finset (Sym2 Pos)} {P : Sym2 Pos}
    (h : K.IsMatching C N) (hP : K.IsPair C P)
    (hdisj : ∀ Q ∈ N, Disjoint P.toFinset Q.toFinset) : K.IsMatching C (insert P N) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
  · rcases Finset.mem_insert.1 hQ with rfl | hQ
    · exact hP
    · exact h.1 Q hQ
  · rcases Finset.mem_insert.1 hQ with hQP | hQN
    · rcases Finset.mem_insert.1 hQ' with hQ'P | hQ'N
      · exact absurd (hQP.trans hQ'P.symm) hne
      · rw [hQP]
        exact hdisj Q' hQ'N
    · rcases Finset.mem_insert.1 hQ' with hQ'P | hQ'N
      · rw [hQ'P]
        exact (hdisj Q hQN).symm
      · exact h.2 Q hQN Q' hQ'N hne

end Matchings

variable [DecidableEq Pos]
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos)}

/-! ## Pins -/

/-- **Pinning, `g ≠_E g'`** (Paper II at main c21fa109, Lemma A.12, ALG-199): the configuration of a
ranked list contracts to `0` along a pair whose literals have ground arguments `g` and `g'` that are
not equal modulo `E`. The equation `g ≐ g'` has no unifier, and a contraction by unifiers is a
combination of configurations `[Lθ]` for unifiers `θ`. -/
theorem contract_pin_of_not_eqv (hK : K.OnRankedLists) (hU : K.ContractsByUnifiers)
    {M : RankedList Symbol Pos} (hM : M.Ranked ar) {p q : Pos} {s : Sign} {a : Symbol}
    {g g' : RankedTerm Symbol} (hp : p ∈ M.positions) (hq : q ∈ M.positions) (hpq : p ≠ q)
    (hip : M.item p = ⟨some (s, a), g⟩) (hiq : M.item q = ⟨some (s.flip, a), g'⟩)
    (hg : RankedTerm.vars g = ∅) (hg' : RankedTerm.vars g' = ∅) (h : ¬E.Eqv g g') :
    K.contract (RankedConfiguration.mk M hM) {s(p, q)} = 0 := by
  have hP := hK.isPair (hM := hM) hp hq hpq (by rw [hip]) (by rw [hiq])
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun D hD => ?_)
  obtain ⟨θ, hθ, -⟩ := hU hM hP D hD
  simp only [hip, hiq, subst_of_vars_eq_empty hg, subst_of_vars_eq_empty hg'] at hθ
  exact h hθ

/-- **Pinning, `g =_E g'`** (Paper II at main c21fa109, Lemma A.12, ALG-199): the configuration of a
ranked list contracts to the configuration `[L]` of its other positions along a pair whose literals
have arguments `g` and `g'` equal modulo `E`; Paper II asks for ground arguments, which the proof
does not use. Take a variable `z` that does not occur in the list, and the list obtained by giving
both literals of the pair `P` the argument `z` and adding a pair `Q` of literals `a^s(z)` and
`a^{s̄}(g)` at two new positions. Contracting `P` first gives the configuration of `L` with `Q`, by
(H2), and then `[L]`, by (H1), as `z` does not occur in `L`. Contracting `Q` first gives the
configuration of the given list, by (H1), as `g =_E g'`, and then its contraction along `P`. By (C4)
the two orders agree. -/
theorem contract_pin_of_eqv [Infinite Pos] (hK : K.OnRankedLists) (h4 : K.Staged)
    (hH1 : K.EliminatesRanked) (hH2 : K.DeletesRanked) {M : RankedList Symbol Pos}
    (hM : M.Ranked ar) {p q : Pos} {s : Sign} {a : Symbol} {g g' : RankedTerm Symbol}
    (hp : p ∈ M.positions)
    (hq : q ∈ M.positions) (hpq : p ≠ q) (hip : M.item p = ⟨some (s, a), g⟩)
    (hiq : M.item q = ⟨some (s.flip, a), g'⟩) (h : E.Eqv g g') :
    K.contract (RankedConfiguration.mk M hM) {s(p, q)} =
      Finsupp.single (RankedConfiguration.mk (M.sdiff {p, q}) (hM.sdiff _)) 1 := by
  classical
  -- a variable `z = M.bound` that does not occur in the list
  have hz : M.bound ∉ M.vars := M.bound_notMem_vars
  have hgr : RespectsArity ar g := by simpa [hip] using hM p hp
  have hzg : M.bound ∉ RankedTerm.vars g :=
    fun h' => hz (RankedList.vars_subset hp (by rw [hip]; exact h'))
  -- two new positions
  obtain ⟨r₁, hr₁⟩ := Infinite.exists_notMem_finset M.positions
  obtain ⟨r₂, hr₂⟩ := Infinite.exists_notMem_finset (insert r₁ M.positions)
  have hr₂₁ : r₂ ≠ r₁ := fun h' => hr₂ (h' ▸ Finset.mem_insert_self _ _)
  have hr₂M : r₂ ∉ M.positions := fun h' => hr₂ (Finset.mem_insert_of_mem h')
  have hpr₁ : p ≠ r₁ := fun h' => hr₁ (h' ▸ hp)
  have hpr₂ : p ≠ r₂ := fun h' => hr₂M (h' ▸ hp)
  have hqr₁ : q ≠ r₁ := fun h' => hr₁ (h' ▸ hq)
  have hqr₂ : q ≠ r₂ := fun h' => hr₂M (h' ▸ hq)
  -- the list `M'`: `P` on `z`, and the pair `Q = [a^s(z), a^{s̄}(g)]` at `r₁` and `r₂`
  obtain ⟨M', hM'def⟩ : ∃ M' : RankedList Symbol Pos,
      M' = (((M.extend p ⟨some (s, a), .var M.bound⟩).extend q
        ⟨some (s.flip, a), .var M.bound⟩).extend r₁ ⟨some (s, a), .var M.bound⟩).extend r₂
          ⟨some (s.flip, a), g⟩ := ⟨_, rfl⟩
  have hM' : M'.Ranked ar := by
    rw [hM'def]
    refine RankedList.Ranked.extend (RankedList.Ranked.extend (RankedList.Ranked.extend
      (RankedList.Ranked.extend hM p ?_) q ?_) r₁ ?_) r₂ hgr <;> trivial
  have hpos' : M'.positions = insert r₂ (insert r₁ M.positions) := by
    rw [hM'def]
    simp only [RankedList.positions_extend, Finset.insert_eq_of_mem hp,
      Finset.insert_eq_of_mem hq]
  have hi₂ : M'.item r₂ = ⟨some (s.flip, a), g⟩ := by
    rw [hM'def, RankedList.item_extend_self]
  have hi₁ : M'.item r₁ = ⟨some (s, a), .var M.bound⟩ := by
    rw [hM'def, RankedList.item_extend_of_ne _ _ hr₂₁.symm, RankedList.item_extend_self]
  have hiq' : M'.item q = ⟨some (s.flip, a), .var M.bound⟩ := by
    rw [hM'def, RankedList.item_extend_of_ne _ _ hqr₂, RankedList.item_extend_of_ne _ _ hqr₁,
      RankedList.item_extend_self]
  have hip' : M'.item p = ⟨some (s, a), .var M.bound⟩ := by
    rw [hM'def, RankedList.item_extend_of_ne _ _ hpr₂, RankedList.item_extend_of_ne _ _ hpr₁,
      RankedList.item_extend_of_ne _ _ hpq, RankedList.item_extend_self]
  have hio : ∀ o, o ≠ p → o ≠ q → o ≠ r₁ → o ≠ r₂ → M'.item o = M.item o :=
    fun o h₁ h₂ h₃ h₄ => by
      rw [hM'def, RankedList.item_extend_of_ne _ _ h₄, RankedList.item_extend_of_ne _ _ h₃,
        RankedList.item_extend_of_ne _ _ h₂, RankedList.item_extend_of_ne _ _ h₁]
  have hpM' : p ∈ M'.positions := by
    rw [hpos']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have hqM' : q ∈ M'.positions := by
    rw [hpos']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
  have hr₁M' : r₁ ∈ M'.positions := by
    rw [hpos']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hr₂M' : r₂ ∈ M'.positions := by
    rw [hpos']
    exact Finset.mem_insert_self _ _
  -- `{P, Q}` is a matching of `[M']`
  have hPp : K.IsPair (RankedConfiguration.mk M' hM') s(p, q) :=
    hK.isPair hpM' hqM' hpq (by rw [hip']) (by rw [hiq'])
  have hQp : K.IsPair (RankedConfiguration.mk M' hM') s(r₁, r₂) :=
    hK.isPair hr₁M' hr₂M' hr₂₁.symm (by rw [hi₁]) (by rw [hi₂])
  have hdisjPQ : Disjoint (s(p, q)).toFinset (s(r₁, r₂)).toFinset := by
    simp only [Finset.disjoint_left, Sym2.mem_toFinset, Sym2.mem_iff]
    rintro o (rfl | rfl) (rfl | rfl)
    exacts [hpr₁ rfl, hpr₂ rfl, hqr₁ rfl, hqr₂ rfl]
  have hmatch : K.IsMatching (RankedConfiguration.mk M' hM') {s(p, q), s(r₁, r₂)} :=
    (K.isMatching_singleton hQp).insert hPp fun Q hQ => by
      rw [Finset.mem_singleton.1 hQ]
      exact hdisjPQ
  have hne : s(p, q) ≠ s(r₁, r₂) := fun h' => by
    have hpm : p ∈ s(r₁, r₂) := h' ▸ Sym2.mem_mk_left p q
    rcases Sym2.mem_iff.1 hpm with h'' | h''
    exacts [hpr₁ h'', hpr₂ h'']
  have hd : Disjoint ({s(p, q)} : Finset (Sym2 Pos)) {s(r₁, r₂)} := Finset.disjoint_singleton.2 hne
  have hm₁ : K.IsMatching (RankedConfiguration.mk M' hM') ({s(p, q)} ∪ {s(r₁, r₂)}) := by
    rw [← Finset.insert_eq]
    exact hmatch
  have hm₂ : K.IsMatching (RankedConfiguration.mk M' hM') ({s(r₁, r₂)} ∪ {s(p, q)}) := by
    rw [Finset.union_comm]
    exact hm₁
  have hPQ := h4.2 hd hm₁
  have hQP := h4.2 hd.symm hm₂
  rw [Finset.union_comm] at hQP
  -- `P` first, by (H2) and then (H1)
  have hr₁' : r₁ ∈ (M'.sdiff {p, q}).positions := by
    refine Finset.mem_sdiff.2 ⟨hr₁M', ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpr₁.symm, hqr₁.symm⟩
  have hr₂' : r₂ ∈ (M'.sdiff {p, q}).positions := by
    refine Finset.mem_sdiff.2 ⟨hr₂M', ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpr₂.symm, hqr₂.symm⟩
  rw [hH2 hM' hpM' hqM' hpq hip' hiq',
    Finsupp.sum_single_index (h := fun D c => c • K.contract D {s(r₁, r₂)}) (zero_smul _ _),
    one_smul, hH1 (hM'.sdiff _) hgr hr₁' hr₂' hr₂₁.symm hi₁ hi₂ hzg] at hPQ
  -- `Q` first, by (H1)
  rw [hH1 hM' hgr hr₁M' hr₂M' hr₂₁.symm hi₁ hi₂ hzg,
    Finsupp.sum_single_index (h := fun D c => c • K.contract D {s(p, q)}) (zero_smul _ _),
    one_smul] at hQP
  -- the configuration reached by `Q` first is that of the given list
  have he : (inst (M'.sdiff {r₁, r₂}) (hM'.sdiff _) (RankedSubst.single M.bound g hgr) :
      RankedConfiguration E Pos) = RankedConfiguration.mk M hM := by
    refine (mk_eq_mk_of_eqv ?_ fun o ho => ?_).symm
    · ext o
      simp only [RankedList.positions_subst, RankedList.positions_sdiff, hpos', Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h₁
        exact ⟨Or.inr (Or.inr h₁), fun h₃ => h₃.elim (fun e => hr₁ (e ▸ h₁))
          (fun e => hr₂M (e ▸ h₁))⟩
      · rintro ⟨h₁ | h₁ | h₁, h₃⟩
        · exact absurd (Or.inr h₁) h₃
        · exact absurd (Or.inl h₁) h₃
        · exact h₁
    · have hor₁ : o ≠ r₁ := fun e => hr₁ (e ▸ ho)
      have hor₂ : o ≠ r₂ := fun e => hr₂M (e ▸ ho)
      show (M'.item o).head = (M.item o).head ∧
        E.Eqv (subst (RankedSubst.single M.bound g hgr) (M'.item o).arg) (M.item o).arg
      by_cases hop : o = p
      · rw [hop, hip', hip]
        refine ⟨rfl, ?_⟩
        show E.Eqv (RankedSubst.single M.bound g hgr M.bound) g
        rw [RankedSubst.single_apply_self]
        exact EquationalTheory.Eqv.refl _
      by_cases hoq : o = q
      · rw [hoq, hiq', hiq]
        refine ⟨rfl, ?_⟩
        show E.Eqv (RankedSubst.single M.bound g hgr M.bound) g'
        rw [RankedSubst.single_apply_self]
        exact h
      rw [hio o hop hoq hor₁ hor₂, RankedSubst.subst_single_of_notMem hgr
        (fun hzo => hz (RankedList.vars_subset ho hzo))]
      exact ⟨rfl, EquationalTheory.Eqv.refl _⟩
  -- the configuration reached by `P` first is `[L]`
  have hd' : (inst ((M'.sdiff {p, q}).sdiff {r₁, r₂}) ((hM'.sdiff _).sdiff _)
      (RankedSubst.single M.bound g hgr) : RankedConfiguration E Pos) =
      RankedConfiguration.mk (M.sdiff {p, q}) (hM.sdiff _) := by
    refine (mk_eq_mk_of_eqOn ?_ fun o ho => ?_).symm
    · ext o
      simp only [RankedList.positions_subst, RankedList.positions_sdiff, hpos', Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨Or.inr (Or.inr h₁), h₂⟩, fun h₃ => h₃.elim (fun e => hr₁ (e ▸ h₁))
          (fun e => hr₂M (e ▸ h₁))⟩
      · rintro ⟨⟨h₁ | h₁ | h₁, h₂⟩, h₃⟩
        · exact absurd (Or.inr h₁) h₃
        · exact absurd (Or.inl h₁) h₃
        · exact ⟨h₁, h₂⟩
    · obtain ⟨ho, ho'⟩ := Finset.mem_sdiff.1 ho
      have hop : o ≠ p := fun e => ho' (by simp [e])
      have hoq : o ≠ q := fun e => ho' (by simp [e])
      have hor₁ : o ≠ r₁ := fun e => hr₁ (e ▸ ho)
      have hor₂ : o ≠ r₂ := fun e => hr₂M (e ▸ ho)
      show (⟨(M'.item o).head, subst (RankedSubst.single M.bound g hgr) (M'.item o).arg⟩ :
        RankedItem Symbol) = M.item o
      rw [hio o hop hoq hor₁ hor₂, RankedSubst.subst_single_of_notMem hgr
        (fun hzo => hz (RankedList.vars_subset ho hzo))]
  rw [he] at hQP
  rw [← hQP, hPQ, hd']

/-- **Pinning** (Paper II at main c21fa109, Lemma A.12, ALG-199): the configuration of a ranked list
contracts along a pair whose literals have ground arguments `g` and `g'` to the configuration `[L]`
of its other positions if `g =_E g'`, and to `0` otherwise. -/
theorem contract_pin [Infinite Pos] (hK : K.OnRankedLists) (hU : K.ContractsByUnifiers)
    (h4 : K.Staged) (hH1 : K.EliminatesRanked) (hH2 : K.DeletesRanked) {M : RankedList Symbol Pos}
    (hM : M.Ranked ar) {p q : Pos} {s : Sign} {a : Symbol} {g g' : RankedTerm Symbol}
    (hp : p ∈ M.positions) (hq : q ∈ M.positions) (hpq : p ≠ q)
    (hip : M.item p = ⟨some (s, a), g⟩) (hiq : M.item q = ⟨some (s.flip, a), g'⟩)
    (hg : RankedTerm.vars g = ∅) (hg' : RankedTerm.vars g' = ∅) [Decidable (E.Eqv g g')] :
    K.contract (RankedConfiguration.mk M hM) {s(p, q)} =
      if E.Eqv g g' then Finsupp.single (RankedConfiguration.mk (M.sdiff {p, q}) (hM.sdiff _)) 1
      else 0 := by
  split_ifs with h
  · exact contract_pin_of_eqv hK h4 hH1 hH2 hM hp hq hpq hip hiq h
  · exact contract_pin_of_not_eqv hK hU hM hp hq hpq hip hiq hg hg' h

/-! ## Half-pins -/

/-- **Deleting a half-pin** (Paper II at main c21fa109, the proof of Lemma A.13, ALG-203): take the
product of the configuration of a ranked list `L` with a half-pin `f^+(u)` at `r` and of a literal
`f^-(w)` at a new position `r'`. Contracting the pair `F` of the two deletes it, by (H1), as `w` can
be taken apart from `L`: the contraction is the configuration of `L` without `r`. -/
theorem contract_mul_halfPin (hK : K.OnRankedLists) (hH1 : K.EliminatesRanked)
    {L : RankedList Symbol Pos} (hL : L.Ranked ar) {r r' : Pos} (hr : r ∈ L.positions)
    (hr' : r' ∉ L.positions) {f : Symbol} (hf : (L.item r).head = some (.pos, f)) (w : ℕ) :
    K.contract (K.mul (RankedConfiguration.mk L hL)
        (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var w⟩)
          (RankedList.ranked_single r' trivial))) {s(r', r)} =
      Finsupp.single (RankedConfiguration.mk (L.sdiff {r}) (hL.sdiff _)) 1 := by
  classical
  have hw : L.bound ∉ L.vars := L.bound_notMem_vars
  -- `[f^-(w)]` is `[f^-(w')]` for the variable `w' = L.bound`, apart from `L`
  have hren : (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var w⟩)
      (RankedList.ranked_single r' trivial) : RankedConfiguration E Pos) =
      RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var L.bound⟩)
        (RankedList.ranked_single r' trivial) :=
    mk_eq_mk.2 ⟨rfl, Equiv.swap w L.bound, fun _ _ => ⟨rfl, by
      show E.Eqv (.var L.bound) (.var (Equiv.swap w L.bound w))
      rw [Equiv.swap_apply_left]
      exact EquationalTheory.Eqv.refl _⟩⟩
  have hapart : L.Apart (RankedList.single r' ⟨some (.neg, f), .var L.bound⟩) := by
    rw [RankedList.Apart, RankedList.vars_single, RankedTerm.vars_var]
    exact Finset.disjoint_singleton_right.2 hw
  have hdisj : Disjoint (RankedConfiguration.mk L hL : RankedConfiguration E Pos).positions
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var w⟩)
        (RankedList.ranked_single r' trivial) : RankedConfiguration E Pos).positions := by
    rw [positions_mk, positions_mk, RankedList.positions_single]
    exact Finset.disjoint_singleton_right.2 hr'
  have hS : (RankedList.single r' (⟨some (.neg, f), .var L.bound⟩ : RankedItem Symbol)).Ranked ar :=
    RankedList.ranked_single r' trivial
  rw [hK.mul_eq _ _ hdisj, hren, mk_mul_mk_of_apart (hL := hL) (hL' := hS) hapart]
  -- (H1) on `{r', r}`: the variable `w'` against the argument `u` of the half-pin
  have hu : L.item r = ⟨some (Sign.neg.flip, f), (L.item r).arg⟩ := by
    show L.item r = ⟨some (.pos, f), (L.item r).arg⟩
    rw [← hf]
  have hrr' : r' ≠ r := fun e => hr' (e ▸ hr)
  rw [hH1 (hL.glue hS) (hL r hr)
    (Finset.mem_union_right _ (Finset.mem_singleton_self r'))
    (Finset.mem_union_left _ hr) hrr'
    (by rw [RankedList.item_glue_of_not_mem hr']; rfl)
    (by rw [RankedList.item_glue_of_mem hr]; exact hu)
    (fun h => hw (RankedList.vars_subset hr h))]
  congr 1
  refine (mk_eq_mk_of_eqOn ?_ fun o ho => ?_).symm
  · ext o
    simp only [RankedList.positions_subst, RankedList.positions_sdiff, RankedList.positions_glue,
      RankedList.positions_single, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨Or.inl h₁, fun h₃ => h₃.elim (fun e => hr' (e ▸ h₁)) h₂⟩
    · rintro ⟨h₁ | h₁, h₂⟩
      · exact ⟨h₁, fun e => h₂ (Or.inr e)⟩
      · exact absurd (Or.inl h₁) h₂
  · have hoL := (Finset.mem_sdiff.1 ho).1
    show (⟨((L.glue _).item o).head,
      subst (RankedSubst.single L.bound (L.item r).arg (hL r hr)) ((L.glue _).item o).arg⟩ :
        RankedItem Symbol) = L.item o
    rw [RankedList.item_glue_of_mem hoL, RankedSubst.subst_single_of_notMem _
      (fun h => hw (RankedList.vars_subset hoL h))]

/-- **Deleting a half-pin after a matching** (Paper II at main c21fa109, the proof of Lemma A.13(1),
ALG-203): for a ranked list `L` with a half-pin `f^+(u)` at a position `r` outside the pairs of a
matching `N`, `[L without r]/N = δ([L]/N)`, for the deletion `δ` of `r`, extended linearly. Take a
literal `f^-(w)` at a new position `r'`, and contract the product of `[L]` and `[f^-(w)]` along `N`
and the pair `F` on `r'` and `r`. Contracting `F` first gives the configuration of `L` without `r`,
by (H1), and then its contraction along `N`. Contracting `N` first gives `([L]/N) [f^-(w)]`, by
(C3); each of its configurations is `[L'θ] [f^-(w)]` for the list `L'` of `L` outside `N`, by the
contraction by unifiers and (C4), and contracting `F` deletes the pair, by (H1), which gives
`δ([L]/N)`. By (C4) the two orders agree. -/
theorem contract_sdiff_halfPin [Infinite Pos] (hK : K.OnRankedLists) (hU : K.ContractsByUnifiers)
    (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked) {L : RankedList Symbol Pos}
    (hL : L.Ranked ar) {N : Finset (Sym2 Pos)} (hN : K.IsMatching (RankedConfiguration.mk L hL) N)
    {r : Pos} (hr : r ∈ L.positions) (hrN : ∀ P ∈ N, r ∉ P) {f : Symbol}
    (hf : (L.item r).head = some (.pos, f)) :
    K.contract (RankedConfiguration.mk (L.sdiff {r}) (hL.sdiff _)) N =
      Finsupp.mapDomain (fun D => D.sdiff {r}) (K.contract (RankedConfiguration.mk L hL) N) := by
  classical
  -- a new position `r'` for the literal `f^-(0)`
  obtain ⟨r', hr'⟩ := Infinite.exists_notMem_finset L.positions
  have hrr' : r' ≠ r := fun e => hr' (e ▸ hr)
  have hF : (RankedList.single r' (⟨some (.neg, f), .var 0⟩ : RankedItem Symbol)).Ranked ar :=
    RankedList.ranked_single r' trivial
  have hdisj : Disjoint (K.positions (RankedConfiguration.mk L hL))
      (K.positions
        (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var 0⟩) hF)) := by
    rw [hK.positions_eq, hK.positions_eq, positions_mk, positions_mk, RankedList.positions_single]
    exact Finset.disjoint_singleton_right.2 hr'
  have hNL : ∀ P ∈ N, ∀ o ∈ P, o ∈ L.positions := fun P hP o ho => by
    have h := (hN.1 P hP).2.1 o ho
    rwa [hK.positions_eq, positions_mk] at h
  -- `N` with the pair `F = {r', r}` is a matching of the product
  have hNX : K.IsMatching (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var 0⟩) hF)) N :=
    hN.mono (by rw [K.positions_mul hdisj]; exact Finset.subset_union_left)
      fun o ho => K.typ_mul_left hdisj ho
  have hr'X : r' ∈ K.positions
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var 0⟩) hF) := by
    rw [hK.positions_eq, positions_mk, RankedList.positions_single]
    exact Finset.mem_singleton_self r'
  have hrX : r ∈ K.positions (RankedConfiguration.mk L hL) := by
    rw [hK.positions_eq, positions_mk]
    exact hr
  have hFX : K.IsPair (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var 0⟩) hF)) s(r', r) :=
    hK.isPair_of_typ (s := .neg) (a := f)
      (by rw [K.positions_mul hdisj]; exact Finset.mem_union_right _ hr'X)
      (by rw [K.positions_mul hdisj]; exact Finset.mem_union_left _ hrX) hrr'
      (by
        rw [K.typ_mul_right hdisj hr'X, hK.typ_eq _ _ (Finset.mem_singleton_self r'),
          typ_mk_of_mem (Finset.mem_singleton_self r')]
        rfl)
      (by rw [K.typ_mul_left hdisj hrX, hK.typ_eq _ _ hr, typ_mk_of_mem hr, hf]; rfl)
  have hFN : s(r', r) ∉ N := fun h => hr' (hNL _ h r' (Sym2.mem_mk_left _ _))
  have hmatch : K.IsMatching (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var 0⟩) hF))
      (insert s(r', r) N) :=
    hNX.insert hFX fun Q hQ => by
      rw [Finset.disjoint_left]
      intro o ho ho'
      have hoQ := Sym2.mem_toFinset.1 ho'
      rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 ho) with rfl | rfl
      · exact hr' (hNL Q hQ _ hoQ)
      · exact hrN Q hQ hoQ
  have hm₁ : K.IsMatching (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var 0⟩) hF))
      ({s(r', r)} ∪ N) := by
    rw [← Finset.insert_eq]
    exact hmatch
  have hm₂ : K.IsMatching (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var 0⟩) hF))
      (N ∪ {s(r', r)}) := by
    rw [Finset.union_comm]
    exact hm₁
  have hFirst := h4.2 (Finset.disjoint_singleton_left.2 hFN) hm₁
  have hLast := h4.2 (Finset.disjoint_singleton_right.2 hFN) hm₂
  rw [Finset.union_comm] at hLast
  -- `F` first
  rw [contract_mul_halfPin hK hH1 hL hr hr' hf 0,
    Finsupp.sum_single_index (h := fun D c => c • K.contract D N) (zero_smul _ _), one_smul]
    at hFirst
  -- `N` first, by (C3)
  rw [h3 hdisj hN, Finsupp.sum_mapDomain_index
    (h := fun D c => c • K.contract D {s(r', r)}) (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)] at hLast
  rw [← hFirst, hLast, Finsupp.mapDomain]
  refine Finsupp.sum_congr fun D hD => ?_
  obtain ⟨θ, -, rfl⟩ := exists_inst_of_mem_support hK hU h4 hL hN hD
  have hrD : r ∈ ((L.sdiff (pairSupport N)).subst θ).positions :=
    Finset.mem_sdiff.2 ⟨hr, fun h => by
      obtain ⟨P, hP, hrP⟩ := mem_pairSupport.1 h
      exact hrN P hP hrP⟩
  have hr'D : r' ∉ ((L.sdiff (pairSupport N)).subst θ).positions :=
    fun h => hr' (Finset.mem_sdiff.1 h).1
  have hD' : K.contract (K.mul (inst (L.sdiff (pairSupport N)) (hL.sdiff _) θ)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), .var 0⟩) hF))
      {s(r', r)} =
      Finsupp.single ((inst (L.sdiff (pairSupport N)) (hL.sdiff _) θ :
        RankedConfiguration E Pos).sdiff {r}) 1 :=
    contract_mul_halfPin hK hH1 _ hrD hr'D hf 0
  rw [hD', Finsupp.smul_single_one]

/-- **Half-pins, part (1)** (Paper II at main c21fa109, Lemma A.13(1), ALG-203): for a matching `N`
of a ranked list `C`, the list `C_z` of `C` with a half-pin `f^+(z)` at a new position `r`, and the
deletion `δ` of `r`, extended linearly, `C/N = δ(C_z/N)` (`contract_sdiff_halfPin`, as `C` is `C_z`
without `r`). Paper II takes `z` a variable of `C` and `f` a symbol that does not occur in `C`; here
`f` and `z` are any. -/
theorem contract_eq_mapDomain_halfPin [Infinite Pos] (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    {C : RankedList Symbol Pos} (hC : C.Ranked ar) {N : Finset (Sym2 Pos)}
    (hN : K.IsMatching (RankedConfiguration.mk C hC) N) {r : Pos} (hr : r ∉ C.positions)
    (f : Symbol) (z : ℕ) :
    K.contract (RankedConfiguration.mk C hC) N =
      Finsupp.mapDomain (fun D => D.sdiff {r})
        (K.contract (RankedConfiguration.mk (C.extend r ⟨some (.pos, f), .var z⟩)
          (hC.extend r trivial)) N) := by
  have hNz : K.IsMatching (RankedConfiguration.mk (C.extend r ⟨some (.pos, f), .var z⟩)
      (hC.extend r trivial)) N :=
    hN.mono (by
      rw [hK.positions_eq, hK.positions_eq, positions_mk, positions_mk,
        RankedList.positions_extend]
      exact Finset.subset_insert _ _)
      fun o ho => by
        rw [hK.positions_eq, positions_mk] at ho
        have hor : o ≠ r := fun e => hr (e ▸ ho)
        rw [hK.typ_eq _ _ (Finset.mem_insert_of_mem ho), hK.typ_eq _ _ ho,
          typ_mk_of_mem (Finset.mem_insert_of_mem ho), typ_mk_of_mem ho,
          RankedList.item_extend_of_ne _ _ hor]
  have hrN : ∀ P ∈ N, r ∉ P := fun P hP hrP => by
    have h := (hN.1 P hP).2.1 r hrP
    rw [hK.positions_eq, positions_mk] at h
    exact hr h
  rw [← contract_sdiff_halfPin hK hU h3 h4 hH1
    (hC.extend r (e := ⟨some (.pos, f), .var z⟩) trivial) hNz
    (Finset.mem_insert_self _ _) hrN (by rw [RankedList.item_extend_self])]
  congr 1
  refine mk_eq_mk_of_eqOn ?_ fun o ho => RankedList.item_extend_of_ne _ _ fun e => hr (e ▸ ho)
  rw [RankedList.positions_sdiff, RankedList.positions_extend,
    Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self r), Finset.sdiff_singleton_eq_erase,
    Finset.erase_eq_self.2 hr]

end LinearContractionSystem

/-! ## Half-pins with ground arguments -/

namespace RankedConfiguration

/-- The argument at `r` of a configuration is ground: a list of the configuration has a ground
argument at `r`. -/
def GroundAt (r : Pos) (D : RankedConfiguration E Pos) : Prop :=
  ∃ (L : RankedList Symbol Pos) (hL : L.Ranked ar), D = mk L hL ∧ r ∈ L.positions ∧
    RankedTerm.vars (L.item r).arg = ∅

/-- The argument at `r` of a configuration is `κ` modulo `E`: a list of the configuration has, at
`r`, an argument equal to `κ` modulo `E`. -/
def ArgEqvAt (r : Pos) (κ : RankedTerm Symbol) (D : RankedConfiguration E Pos) : Prop :=
  ∃ (L : RankedList Symbol Pos) (hL : L.Ranked ar), D = mk L hL ∧ r ∈ L.positions ∧
    E.Eqv (L.item r).arg κ

/-- If a list of a configuration has a ground argument at `r`, the argument of the configuration
at `r` is `κ` modulo `E` exactly when that argument is: every list of the configuration has there
an argument equal to it modulo `E`, as renaming fixes ground terms. -/
theorem argEqvAt_mk_iff {L : RankedList Symbol Pos} {hL : L.Ranked ar} {r : Pos}
    (hr : r ∈ L.positions) (hg : RankedTerm.vars (L.item r).arg = ∅) (κ : RankedTerm Symbol) :
    (mk L hL : RankedConfiguration E Pos).ArgEqvAt r κ ↔ E.Eqv (L.item r).arg κ := by
  refine ⟨fun ⟨L', hL', h, _, h'⟩ => ?_, fun h => ⟨L, hL, rfl, hr, h⟩⟩
  obtain ⟨-, σ, hσ⟩ := mk_eq_mk.1 h
  have h₁ := (hσ r hr).2
  rw [subst_of_vars_eq_empty hg] at h₁
  exact h₁.symm.trans h'

end RankedConfiguration

/-- The image under `g` of the part of a finite combination where `P` holds, as one sum over
the combination. -/
theorem mapDomain_filter_eq_sum {α β M : Type*} [AddCommMonoid M] (g : α → β) (P : α → Prop)
    [DecidablePred P] (c : α →₀ M) :
    Finsupp.mapDomain g (c.filter P) =
      c.sum fun a m => if P a then Finsupp.single (g a) m else 0 := by
  rw [Finsupp.filter_eq_sum, Finsupp.mapDomain_finsetSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by simp only [Finsupp.mapDomain_single]


namespace LinearContractionSystem

variable [DecidableEq Pos]
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos)}

/-- **Pinning a half-pin** (Paper II at main c21fa109, the proof of Lemma A.13(2), ALG-203): take
the product of a configuration `D` with a half-pin `f^+(u)` at `r`, `u` ground, and of a literal
`f^-(κ)` at a new position `r'`, `κ` ground. Contracting the pair `F` of the two gives `D` without
`r` when `u =_E κ`, and `0` otherwise, by Lemma A.12. -/
theorem contract_mul_groundPin [Infinite Pos] (hK : K.OnRankedLists) (hU : K.ContractsByUnifiers)
    (h4 : K.Staged) (hH1 : K.EliminatesRanked) (hH2 : K.DeletesRanked)
    {D : RankedConfiguration E Pos} {r r' : Pos} (hD : D.GroundAt r) (hr' : r' ∉ D.positions)
    {f : Symbol} (hf : D.typ r = some (.pos, f)) {κ : RankedTerm Symbol}
    (hκ : RespectsArity ar κ) (hκg : RankedTerm.vars κ = ∅) [Decidable (D.ArgEqvAt r κ)] :
    K.contract (K.mul D (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩)
        (RankedList.ranked_single r' hκ))) {s(r', r)} =
      if D.ArgEqvAt r κ then Finsupp.single (D.sdiff {r}) 1 else 0 := by
  classical
  obtain ⟨L, hL, rfl, hr, hg⟩ := hD
  have hr'L : r' ∉ L.positions := by rwa [positions_mk] at hr'
  have hrr' : r' ≠ r := fun e => hr'L (e ▸ hr)
  have hS : (RankedList.single r' (⟨some (.neg, f), κ⟩ : RankedItem Symbol)).Ranked ar :=
    RankedList.ranked_single r' hκ
  have hapart : L.Apart (RankedList.single r' ⟨some (.neg, f), κ⟩) := by
    rw [RankedList.Apart, RankedList.vars_single, hκg]
    exact Finset.disjoint_empty_right _
  have hdisj : Disjoint (RankedConfiguration.mk L hL : RankedConfiguration E Pos).positions
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hS :
        RankedConfiguration E Pos).positions := by
    rw [positions_mk, positions_mk, RankedList.positions_single]
    exact Finset.disjoint_singleton_right.2 hr'L
  rw [hK.mul_eq _ _ hdisj, mk_mul_mk_of_apart (hL := hL) (hL' := hS) hapart]
  have hhead : (L.item r).head = some (.pos, f) := by rwa [typ_mk_of_mem hr] at hf
  have hu : (L.glue (RankedList.single r' ⟨some (.neg, f), κ⟩)).item r =
      ⟨some (Sign.neg.flip, f), (L.item r).arg⟩ := by
    rw [RankedList.item_glue_of_mem hr]
    show L.item r = ⟨some (.pos, f), (L.item r).arg⟩
    rw [← hhead]
  rw [contract_pin hK hU h4 hH1 hH2 (hL.glue hS)
    (Finset.mem_union_right _ (Finset.mem_singleton_self r')) (Finset.mem_union_left _ hr) hrr'
    (by rw [RankedList.item_glue_of_not_mem hr'L, RankedList.item_single]) hu hκg hg]
  have hsd : (RankedConfiguration.mk
      ((L.glue (RankedList.single r' ⟨some (.neg, f), κ⟩)).sdiff {r', r})
      ((hL.glue hS).sdiff _) : RankedConfiguration E Pos) =
      (RankedConfiguration.mk L hL : RankedConfiguration E Pos).sdiff {r} := by
    rw [sdiff_mk]
    refine mk_eq_mk_of_eqOn ?_ fun o ho => ?_
    · ext o
      simp only [RankedList.positions_sdiff, RankedList.positions_glue,
        RankedList.positions_single, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h₁ | h₁, h₂⟩
        · exact ⟨h₁, fun e => h₂ (Or.inr e)⟩
        · exact absurd (Or.inl h₁) h₂
      · rintro ⟨h₁, h₂⟩
        exact ⟨Or.inl h₁, fun h₃ => h₃.elim (fun e => hr'L (e ▸ h₁)) h₂⟩
    · have hoL : o ∈ L.positions := by
        simp only [RankedList.positions_sdiff, RankedList.positions_glue,
          RankedList.positions_single, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at ho
        rcases ho with ⟨h₁ | h₁, h₂⟩
        · exact h₁
        · exact absurd (Or.inl h₁) h₂
      show L.item o = (L.glue _).item o
      rw [RankedList.item_glue_of_mem hoL]
  by_cases h : E.Eqv κ (L.item r).arg
  · rw [ite_eq_left h, ite_eq_left ((argEqvAt_mk_iff (hL := hL) hr hg κ).2 h.symm), hsd]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((argEqvAt_mk_iff (hL := hL) hr hg κ).1 h').symm]

/-- **Specialising a half-pin after a matching** (Paper II at main c21fa109, the proof of Lemma
A.13(2), ALG-203): for a ranked list `L` with a half-pin `f^+(z)`, `z` a variable, at a position
`r` outside the pairs of a matching `N`, if the argument at `r` is ground in every configuration of
`[L]/N`, then, for every ground term `κ`, `[(L without r){z ↦ κ}]/N` is the image under the
deletion `δ` of `r` of the part of `[L]/N` made of the configurations whose argument at `r` is `κ`
modulo `E`. Take a literal `f^-(κ)` at a new position `r'`, and contract the product of `[L]` and
`[f^-(κ)]` along `N` and the pair `F` on `r'` and `r`. Contracting `F` first gives
`[(L without r){z ↦ κ}]`, by (H1), and then its contraction along `N`. Contracting `N` first gives
`([L]/N) [f^-(κ)]`, by (C3); in each of its configurations `F` is a pair of ground terms, and
contracting it keeps the configuration, without `r`, when its argument at `r` is `κ` modulo `E`,
and drops it otherwise (`contract_mul_groundPin`, by Lemma A.12, which uses (H2)). By (C4) the two
orders agree. -/
theorem contract_inst_sdiff_halfPin [Infinite Pos] (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {L : RankedList Symbol Pos} (hL : L.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching (RankedConfiguration.mk L hL) N) {r : Pos}
    (hr : r ∈ L.positions) (hrN : ∀ P ∈ N, r ∉ P) {f : Symbol} {z : ℕ}
    (hf : L.item r = ⟨some (.pos, f), .var z⟩)
    (hground : ∀ D ∈ (K.contract (RankedConfiguration.mk L hL) N).support, D.GroundAt r)
    {κ : RankedTerm Symbol} (hκ : RespectsArity ar κ) (hκg : RankedTerm.vars κ = ∅)
    [DecidablePred fun D : RankedConfiguration E Pos => D.ArgEqvAt r κ] :
    K.contract (inst (L.sdiff {r}) (hL.sdiff _) (RankedSubst.single z κ hκ)) N =
      Finsupp.mapDomain (fun D => D.sdiff {r})
        ((K.contract (RankedConfiguration.mk L hL) N).filter fun D => D.ArgEqvAt r κ) := by
  -- a new position `r'` for the literal `f^-(κ)`
  obtain ⟨r', hr'⟩ := Infinite.exists_notMem_finset L.positions
  have hrr' : r' ≠ r := fun e => hr' (e ▸ hr)
  have hF : (RankedList.single r' (⟨some (.neg, f), κ⟩ : RankedItem Symbol)).Ranked ar :=
    RankedList.ranked_single r' hκ
  have hdisj : Disjoint (K.positions (RankedConfiguration.mk L hL))
      (K.positions (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hF)) := by
    rw [hK.positions_eq, hK.positions_eq, positions_mk, positions_mk, RankedList.positions_single]
    exact Finset.disjoint_singleton_right.2 hr'
  have hNL : ∀ P ∈ N, ∀ o ∈ P, o ∈ L.positions := fun P hP o ho => by
    have h := (hN.1 P hP).2.1 o ho
    rwa [hK.positions_eq, positions_mk] at h
  -- `N` with the pair `F = {r', r}` is a matching of the product
  have hNX : K.IsMatching (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hF)) N :=
    hN.mono (by rw [K.positions_mul hdisj]; exact Finset.subset_union_left)
      fun o ho => K.typ_mul_left hdisj ho
  have hr'X : r' ∈ K.positions
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hF) := by
    rw [hK.positions_eq, positions_mk, RankedList.positions_single]
    exact Finset.mem_singleton_self r'
  have hrX : r ∈ K.positions (RankedConfiguration.mk L hL) := by
    rw [hK.positions_eq, positions_mk]
    exact hr
  have hFX : K.IsPair (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hF)) s(r', r) :=
    hK.isPair_of_typ (s := .neg) (a := f)
      (by rw [K.positions_mul hdisj]; exact Finset.mem_union_right _ hr'X)
      (by rw [K.positions_mul hdisj]; exact Finset.mem_union_left _ hrX) hrr'
      (by
        rw [K.typ_mul_right hdisj hr'X, hK.typ_eq _ _ (Finset.mem_singleton_self r'),
          typ_mk_of_mem (Finset.mem_singleton_self r')]
        rfl)
      (by rw [K.typ_mul_left hdisj hrX, hK.typ_eq _ _ hr, typ_mk_of_mem hr, hf]; rfl)
  have hFN : s(r', r) ∉ N := fun h => hr' (hNL _ h r' (Sym2.mem_mk_left _ _))
  have hmatch : K.IsMatching (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hF))
      (insert s(r', r) N) :=
    hNX.insert hFX fun Q hQ => by
      rw [Finset.disjoint_left]
      intro o ho ho'
      have hoQ := Sym2.mem_toFinset.1 ho'
      rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 ho) with rfl | rfl
      · exact hr' (hNL Q hQ _ hoQ)
      · exact hrN Q hQ hoQ
  have hm₁ : K.IsMatching (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hF))
      ({s(r', r)} ∪ N) := by
    rw [← Finset.insert_eq]
    exact hmatch
  have hm₂ : K.IsMatching (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hF))
      (N ∪ {s(r', r)}) := by
    rw [Finset.union_comm]
    exact hm₁
  have hFirst := h4.2 (Finset.disjoint_singleton_left.2 hFN) hm₁
  have hLast := h4.2 (Finset.disjoint_singleton_right.2 hFN) hm₂
  rw [Finset.union_comm] at hLast
  -- `F` first, by (H1): the variable `z` takes the value `κ`, and `F` goes
  have hapart : L.Apart (RankedList.single r' ⟨some (.neg, f), κ⟩) := by
    rw [RankedList.Apart, RankedList.vars_single, hκg]
    exact Finset.disjoint_empty_right _
  have hdisj' : Disjoint (RankedConfiguration.mk L hL : RankedConfiguration E Pos).positions
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hF :
        RankedConfiguration E Pos).positions := by
    rw [positions_mk, positions_mk, RankedList.positions_single]
    exact Finset.disjoint_singleton_right.2 hr'
  have hFz : K.contract (K.mul (RankedConfiguration.mk L hL)
      (RankedConfiguration.mk (RankedList.single r' ⟨some (.neg, f), κ⟩) hF)) {s(r', r)} =
      Finsupp.single (inst (L.sdiff {r}) (hL.sdiff _) (RankedSubst.single z κ hκ)) 1 := by
    have hzr : (L.glue (RankedList.single r' ⟨some (.neg, f), κ⟩)).item r =
        ⟨some (.pos, f), .var z⟩ := by
      rw [RankedList.item_glue_of_mem hr, hf]
    have hκr' : (L.glue (RankedList.single r' ⟨some (.neg, f), κ⟩)).item r' =
        ⟨some (.neg, f), κ⟩ := by
      rw [RankedList.item_glue_of_not_mem hr', RankedList.item_single]
    rw [hK.mul_eq _ _ hdisj', mk_mul_mk_of_apart (hL := hL) (hL' := hF) hapart, Sym2.eq_swap,
      hH1 (hL.glue hF) hκ (Finset.mem_union_left _ hr)
        (Finset.mem_union_right _ (Finset.mem_singleton_self r')) hrr'.symm hzr hκr'
        (by rw [hκg]; exact Finset.notMem_empty z)]
    congr 1
    refine mk_eq_mk_of_eqOn ?_ fun o ho => ?_
    · ext o
      simp only [RankedList.positions_subst, RankedList.positions_sdiff,
        RankedList.positions_glue, RankedList.positions_single, Finset.mem_sdiff,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h₁ | h₁, h₂⟩
        · exact ⟨h₁, fun e => h₂ (Or.inl e)⟩
        · exact absurd (Or.inr h₁) h₂
      · rintro ⟨h₁, h₂⟩
        exact ⟨Or.inl h₁, fun h₃ => h₃.elim h₂ fun e => hr' (e ▸ h₁)⟩
    · have hoL : o ∈ L.positions := by
        simp only [RankedList.positions_subst, RankedList.positions_sdiff,
          RankedList.positions_glue, RankedList.positions_single, Finset.mem_sdiff,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ho
        rcases ho with ⟨h₁ | h₁, h₂⟩
        · exact h₁
        · exact absurd (Or.inr h₁) h₂
      show (⟨(L.item o).head, subst (RankedSubst.single z κ hκ) (L.item o).arg⟩ :
          RankedItem Symbol) =
        ⟨((L.glue _).item o).head, subst (RankedSubst.single z κ hκ) ((L.glue _).item o).arg⟩
      rw [RankedList.item_glue_of_mem hoL]
  rw [hFz, Finsupp.sum_single_index (h := fun D c => c • K.contract D N) (zero_smul _ _),
    one_smul] at hFirst
  -- `N` first, by (C3)
  rw [h3 hdisj hN, Finsupp.sum_mapDomain_index
    (h := fun D c => c • K.contract D {s(r', r)}) (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)] at hLast
  rw [← hFirst, hLast, mapDomain_filter_eq_sum]
  refine Finsupp.sum_congr fun D hD => ?_
  obtain ⟨θ, -, hDθ⟩ := exists_inst_of_mem_support hK hU h4 hL hN hD
  have hrD : r ∈ (L.sdiff (pairSupport N)).positions :=
    Finset.mem_sdiff.2 ⟨hr, fun h => by
      obtain ⟨P, hP, hrP⟩ := mem_pairSupport.1 h
      exact hrN P hP hrP⟩
  have hr'D : r' ∉ D.positions := by
    rw [hDθ, positions_inst]
    exact fun h => hr' (Finset.mem_sdiff.1 h).1
  have hfD : D.typ r = some (.pos, f) := by
    rw [hDθ, typ_inst, typ_mk_of_mem hrD]
    show (L.item r).head = some (.pos, f)
    rw [hf]
  rw [contract_mul_groundPin hK hU h4 hH1 hH2 (hground D hD) hr'D hfD hκ hκg]
  split_ifs
  · exact Finsupp.smul_single_one _ _
  · exact smul_zero _

/-- **Half-pins, part (2)** (Paper II at main c21fa109, Lemma A.13(2), ALG-203): for a matching `N`
of a ranked list `C`, the list `C_z` of `C` with a half-pin `f^+(z)` at a new position `r`, and the
deletion `δ` of `r`, extended linearly: if the argument at `r` is ground in every configuration of
`C_z/N`, then, for every ground term `κ`, `C{z ↦ κ}/N` is the image under `δ` of the part of
`C_z/N` made of the configurations whose argument at `r` is `κ` modulo `E`
(`contract_inst_sdiff_halfPin`, as `C` is `C_z` without `r`). It uses (C3), (C4), (H1) and (H2), the
last through Lemma A.12. Paper II takes `z` a variable of `C`, `f` a symbol that does not occur in
`C`, and infinitely many symbols; here `f` and `z` are any, and new positions, of which there
are infinitely many, take the place of new symbols. -/
theorem contract_inst_eq_mapDomain_halfPin [Infinite Pos] (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {C : RankedList Symbol Pos} (hC : C.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching (RankedConfiguration.mk C hC) N) {r : Pos}
    (hr : r ∉ C.positions) (f : Symbol) (z : ℕ)
    (hground : ∀ D ∈ (K.contract (RankedConfiguration.mk (C.extend r ⟨some (.pos, f), .var z⟩)
      (hC.extend r trivial)) N).support, D.GroundAt r)
    {κ : RankedTerm Symbol} (hκ : RespectsArity ar κ) (hκg : RankedTerm.vars κ = ∅)
    [DecidablePred fun D : RankedConfiguration E Pos => D.ArgEqvAt r κ] :
    K.contract (inst C hC (RankedSubst.single z κ hκ)) N =
      Finsupp.mapDomain (fun D => D.sdiff {r})
        ((K.contract (RankedConfiguration.mk (C.extend r ⟨some (.pos, f), .var z⟩)
          (hC.extend r trivial)) N).filter fun D => D.ArgEqvAt r κ) := by
  have hNz : K.IsMatching (RankedConfiguration.mk (C.extend r ⟨some (.pos, f), .var z⟩)
      (hC.extend r trivial)) N :=
    hN.mono (by
      rw [hK.positions_eq, hK.positions_eq, positions_mk, positions_mk,
        RankedList.positions_extend]
      exact Finset.subset_insert _ _)
      fun o ho => by
        rw [hK.positions_eq, positions_mk] at ho
        have hor : o ≠ r := fun e => hr (e ▸ ho)
        rw [hK.typ_eq _ _ (Finset.mem_insert_of_mem ho), hK.typ_eq _ _ ho,
          typ_mk_of_mem (Finset.mem_insert_of_mem ho), typ_mk_of_mem ho,
          RankedList.item_extend_of_ne _ _ hor]
  have hrN : ∀ P ∈ N, r ∉ P := fun P hP hrP => by
    have h := (hN.1 P hP).2.1 r hrP
    rw [hK.positions_eq, positions_mk] at h
    exact hr h
  rw [← contract_inst_sdiff_halfPin hK hU h3 h4 hH1 hH2
    (hC.extend r (e := ⟨some (.pos, f), .var z⟩) trivial) hNz
    (Finset.mem_insert_self _ _) hrN (RankedList.item_extend_self _ _ _) hground hκ hκg]
  congr 1
  refine mk_eq_mk_of_eqOn ?_ fun o ho => ?_
  · rw [RankedList.positions_subst, RankedList.positions_subst, RankedList.positions_sdiff,
      RankedList.positions_extend, Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self r),
      Finset.sdiff_singleton_eq_erase, Finset.erase_eq_self.2 hr]
  · have hor : o ≠ r := fun e => hr (e ▸ ho)
    show (⟨((C.extend r _).item o).head,
        subst (RankedSubst.single z κ hκ) ((C.extend r _).item o).arg⟩ : RankedItem Symbol) =
      ⟨(C.item o).head, subst (RankedSubst.single z κ hκ) (C.item o).arg⟩
    rw [RankedList.item_extend_of_ne _ _ hor]

end LinearContractionSystem

end Contraction
