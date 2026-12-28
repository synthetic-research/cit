import TranscendentalSyntaxMathlib.Lists.ModuloTheories.Unifiers

/-!
# Substitution rules

Paper II (Algebra) at main c21fa109, Definition 3.41 (ALG-191): substitution rules modulo an
equational theory `E`, the contraction they give, (H1) and (H2) for them, and the indicator rule.

* `EquationalTheory.Rule E k`: for each finite set `V` of variables and each equation `s ≐ t`, a
  finite combination of substitutions on `V` up to renaming, with coefficients in `k`.
* `Rule.IsSubstitutionRule`: the conditions of Definition 3.41, for every equation between ranked
  terms and every `V` that holds its variables (`IsEquationOn`). The combination `R^V_{s,t}` is of
  unifiers of `s ≐ t` on `V`, and depends on `s` and `t` only modulo `E`; it is invariant under
  renaming the variables of `V` (`renameClass`), symmetric in `s` and `t`, and *independent of the
  rest*: for `W` disjoint from `V`, `R^{V ∪ W}_{s,t}` is `R^V_{s,t}` with each unifier, its new
  variables taken outside `W`, extended by the identity on `W` (`extendClass`).
* `Rule.contractPair` and `LinearContractionSystem.ContractsByRule`: a rule contracts the
  configuration of a ranked list with its variables in `V` along a pair whose literals have the
  arguments `s` and `t` to `Σ_θ R^V_{s,t}(θ) [Lθ]`, with `L` the list of the other positions. A
  *staged substitution rule* is a linear contraction system that contracts so by a substitution
  rule and satisfies (C4) (`LinearContractionSystem.Staged`).
* `contractsByUnifiers_of_contractsByRule`: a system that contracts by a substitution rule
  contracts by unifiers.
* `Rule.Eliminates` and `Rule.Deletes`: (H1) and (H2) for a rule, `R^V_{x,t} = [{x ↦ t}]` for a
  variable `x` and a ranked term `t` without `x`, and `R^V_{x,x} = [id]`. A system that contracts by
  such a rule satisfies (H1) and (H2) of Remark 3.21 (`eliminates_of_contractsByRule` and
  `deletes_of_contractsByRule`).
* `Rule.IsIndicatorRule`: each `R^V_{s,t}` is a combination of unifiers of `s ≐ t` on `V` whose
  count `χ_R` is the indicator function of `Sol^V(s ≐ t)`. Under property (F) such a rule exists
  (`exists_isIndicatorRule`), and under count-faithfulness it is unique
  (`Rule.IsIndicatorRule.unique`): it is then *the* indicator rule.

Uses, from the core: from `Interactions/Sign.lean`, `Sign`; from `Sources/RankedTerms.lean`,
`RankedTerm` with `var`, `subst`, and `RespectsArity` with `respectsArity_subst`. From this
package: from `ContractionSystems/ContractionSystem.lean`, `LinearContractionSystem` with
`IsPair` and `contract`; from `EquationalTheories/Terms.lean`, `vars` with `vars_var` and
`mem_vars_subst`, `subst_subst` and `subst_congr`; from `EquationalTheories/Theories.lean`,
`EquationalTheory`, `Eqv` with `Eqv.refl`, and `eqv_subst`; from
`EquationalTheories/Substitutions.lean`, `RankedSubst` with `id`, `respectsArity`, `newVars` and
`mem_newVars`, and, in `EquationalTheory`, `Renaming`, `RenamingClass`, `Unifies` and `Sol`; from
`EquationalTheories/Counts.lean`, in `EquationalTheory`, `chiComb`, `PropertyF` and
`CountFaithful`; from `EquationalTheories/Elimination.lean`, `RankedSubst.single`; from
`RankedLists.lean`, `RankedItem.arg`, and `RankedList` with `positions`, `item`, `vars` with
`vars_subset` and `vars_sdiff_subset`, `sdiff`, and `Ranked` with `Ranked.sdiff`; from
`Configurations.lean`, `RankedConfiguration` with `mk`, `positions_mk`, `inst_id`, and
`instClass` with `instClass_mk`; from `Unifiers.lean`, in `LinearContractionSystem`,
`OnRankedLists` with `OnRankedLists.positions_eq` and `OnRankedLists.isPair`,
`ContractsByUnifiers`, `EliminatesRanked` and `DeletesRanked`.

From Mathlib, the main notions only: `Quot.map`, `Finset.map`, `Finsupp.mapDomain` and
`Finsupp.mapDomain_support`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration
open RankedSubst (newVars mem_newVars)

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {ar : Symbol → ℕ}
  {E : EquationalTheory Symbol ar} {Pos : Type v}

/-- `s ≐ t` is an equation between ranked terms with its variables in `V`. -/
structure IsEquationOn (ar : Symbol → ℕ) (V : Finset ℕ) (s t : RankedTerm Symbol) : Prop where
  /-- The left side is ranked. -/
  left : RespectsArity ar s
  /-- The right side is ranked. -/
  right : RespectsArity ar t
  /-- The variables of the left side lie in `V`. -/
  vars_left : RankedTerm.vars s ⊆ V
  /-- The variables of the right side lie in `V`. -/
  vars_right : RankedTerm.vars t ⊆ V

/-- The shift of the variables past those of `W`: `y ↦ y + (W.sup id + 1)`. -/
def shift (W : Finset ℕ) (y : ℕ) : ℕ :=
  y + (W.sup id + 1)

/-- A shifted variable lies above every variable of `W`. -/
theorem lt_shift {W : Finset ℕ} {w : ℕ} (hw : w ∈ W) (y : ℕ) : w < shift W y := by
  have h := Finset.le_sup (f := id) hw
  simp only [shift, id] at h ⊢
  omega

theorem shift_notMem (W : Finset ℕ) (y : ℕ) : shift W y ∉ W :=
  fun h => lt_irrefl _ (lt_shift h y)

/-- The renaming that fixes the variables of `W` and acts by `π` on the shifted variables. -/
def shiftRenaming (W : Finset ℕ) (π : ℕ → ℕ) (z : ℕ) : ℕ :=
  if z ∈ W then z else shift W (π (z - (W.sup id + 1)))

theorem shiftRenaming_of_mem {W : Finset ℕ} (π : ℕ → ℕ) {z : ℕ} (hz : z ∈ W) :
    shiftRenaming W π z = z :=
  ite_eq_left hz

theorem shiftRenaming_shift (W : Finset ℕ) (π : ℕ → ℕ) (y : ℕ) :
    shiftRenaming W π (shift W y) = shift W (π y) := by
  rw [shiftRenaming, ite_eq_right (shift_notMem W y)]
  simp only [shift, Nat.add_sub_cancel]

namespace RankedSubst

/-- `θ` on renamed variables: the substitution `x ↦ θ(σ⁻¹ x)`, for a permutation `σ` of the
variables. -/
def renameVars (σ : Equiv.Perm ℕ) (θ : RankedSubst ar) : RankedSubst ar :=
  ⟨fun x => θ (σ.symm x), fun x => θ.respectsArity (σ.symm x)⟩

@[simp] theorem renameVars_apply (σ : Equiv.Perm ℕ) (θ : RankedSubst ar) (x : ℕ) :
    θ.renameVars σ x = θ (σ.symm x) :=
  rfl

/-- `θ` extended by the identity on `W`: the variables of `W` are kept, and the values of the other
variables are renamed by `shift W`, which takes their variables outside `W`. -/
def extendId (W : Finset ℕ) (θ : RankedSubst ar) : RankedSubst ar :=
  ⟨fun x => if x ∈ W then .var x else subst (fun y => .var (shift W y)) (θ x), fun x => by
    by_cases hx : x ∈ W
    · simp only [hx, ↓reduceIte]
      trivial
    · simp only [hx, ↓reduceIte]
      exact respectsArity_subst ar (θ := fun y => .var (shift W y)) (fun _ => trivial) _
        (θ.respectsArity x)⟩

theorem extendId_of_mem {W : Finset ℕ} (θ : RankedSubst ar) {x : ℕ} (hx : x ∈ W) :
    θ.extendId W x = .var x :=
  ite_eq_left hx

theorem extendId_of_notMem {W : Finset ℕ} (θ : RankedSubst ar) {x : ℕ} (hx : x ∉ W) :
    θ.extendId W x = subst (fun y => .var (shift W y)) (θ x) :=
  ite_eq_right hx

end RankedSubst

namespace EquationalTheory

/-! ## Renaming the variables of `V`, and extending by the identity -/

/-- Renaming the variables of `V` by `σ` keeps renamings. -/
theorem renaming_renameVars (σ : Equiv.Perm ℕ) {V : Finset ℕ} {θ θ' : RankedSubst ar}
    (h : E.Renaming V θ θ') :
    E.Renaming (V.map σ.toEmbedding) (θ.renameVars σ) (θ'.renameVars σ) := by
  obtain ⟨π, hπ, hθ⟩ := h
  have hnew : ∀ w, w ∈ newVars (V.map σ.toEmbedding) (θ.renameVars σ) → w ∈ newVars V θ :=
    fun w hw => by
      obtain ⟨x, hx, hw⟩ := mem_newVars.1 hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      rw [RankedSubst.renameVars_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hw
      exact mem_newVars.2 ⟨y, hy, hw⟩
  refine ⟨π, fun w₁ hw₁ w₂ hw₂ he => hπ (hnew w₁ hw₁) (hnew w₂ hw₂) he, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
  rw [RankedSubst.renameVars_apply, RankedSubst.renameVars_apply, Equiv.coe_toEmbedding,
    Equiv.symm_apply_apply]
  exact hθ y hy

/-- Renaming the variables of `V` by `σ`, on the classes of substitutions up to renaming. -/
def renameClass (σ : Equiv.Perm ℕ) {V : Finset ℕ} :
    E.RenamingClass V → E.RenamingClass (V.map σ.toEmbedding) :=
  Quot.map (RankedSubst.renameVars σ) fun _ _ h => renaming_renameVars σ h

/-- A new variable of `θ` extended by the identity on `W` is a variable of `W` or a shifted new
variable of `θ`. -/
theorem mem_newVars_extendId {V W : Finset ℕ} {θ : RankedSubst ar} {z : ℕ}
    (hz : z ∈ newVars (V ∪ W) (θ.extendId W)) : z ∈ W ∨ ∃ y ∈ newVars V θ, z = shift W y := by
  obtain ⟨x, hx, hzx⟩ := mem_newVars.1 hz
  by_cases hxW : x ∈ W
  · rw [RankedSubst.extendId_of_mem θ hxW, vars_var, Finset.mem_singleton] at hzx
    exact Or.inl (hzx ▸ hxW)
  · rw [RankedSubst.extendId_of_notMem θ hxW, mem_vars_subst] at hzx
    obtain ⟨y, hy, hzy⟩ := hzx
    rw [vars_var, Finset.mem_singleton] at hzy
    exact Or.inr ⟨y, mem_newVars.2 ⟨x, (Finset.mem_union.1 hx).resolve_right hxW, hy⟩, hzy⟩

/-- Extending by the identity on `W` keeps renamings. -/
theorem renaming_extendId (W : Finset ℕ) {V : Finset ℕ} {θ θ' : RankedSubst ar}
    (h : E.Renaming V θ θ') : E.Renaming (V ∪ W) (θ.extendId W) (θ'.extendId W) := by
  obtain ⟨π, hπ, hθ⟩ := h
  refine ⟨shiftRenaming W π, ?_, fun x hx => ?_⟩
  · intro z₁ hz₁ z₂ hz₂ he
    rcases mem_newVars_extendId hz₁ with h₁ | ⟨y₁, hy₁, rfl⟩ <;>
      rcases mem_newVars_extendId hz₂ with h₂ | ⟨y₂, hy₂, rfl⟩
    · rwa [shiftRenaming_of_mem π h₁, shiftRenaming_of_mem π h₂] at he
    · rw [shiftRenaming_of_mem π h₁, shiftRenaming_shift] at he
      exact absurd (he ▸ h₁) (shift_notMem W (π y₂))
    · rw [shiftRenaming_of_mem π h₂, shiftRenaming_shift] at he
      exact absurd (he.symm ▸ h₂) (shift_notMem W (π y₁))
    · rw [shiftRenaming_shift, shiftRenaming_shift] at he
      have hπy : π y₁ = π y₂ := by simpa only [shift, Nat.add_right_cancel_iff] using he
      rw [hπ hy₁ hy₂ hπy]
  · by_cases hxW : x ∈ W
    · rw [RankedSubst.extendId_of_mem θ' hxW, RankedSubst.extendId_of_mem θ hxW]
      show E.Eqv (.var x) (.var (shiftRenaming W π x))
      rw [shiftRenaming_of_mem π hxW]
      exact Eqv.refl _
    · have hxV : x ∈ V := (Finset.mem_union.1 hx).resolve_right hxW
      rw [RankedSubst.extendId_of_notMem θ' hxW, RankedSubst.extendId_of_notMem θ hxW]
      have h₁ := eqv_subst (hθ x hxV) (σ := fun y => .var (shift W y)) fun _ => trivial
      have hcomm : subst (fun z => .var (shiftRenaming W π z))
          (subst (fun y => .var (shift W y)) (θ x)) =
          subst (fun y => .var (shift W y)) (subst (fun z => .var (π z)) (θ x)) := by
        rw [subst_subst, subst_subst]
        exact subst_congr fun y _ => by
          show RankedTerm.var (shiftRenaming W π (shift W y)) = .var (shift W (π y))
          rw [shiftRenaming_shift]
      rw [hcomm]
      exact h₁

/-- Extending by the identity on `W`, on the classes of substitutions up to renaming: each
substitution, its new variables taken outside `W`, extended by the identity on `W`. -/
def extendClass {V : Finset ℕ} (W : Finset ℕ) : E.RenamingClass V → E.RenamingClass (V ∪ W) :=
  Quot.map (RankedSubst.extendId W) fun _ _ h => renaming_extendId W h

/-! ## Rules -/

variable (E k) in
/-- A *rule* modulo `E` with coefficients in `k` (Paper II at main c21fa109, Definition 3.41,
ALG-191): for each finite set `V` of variables and each equation `s ≐ t`, a finite combination
`R^V_{s,t}` of substitutions on `V` up to renaming. -/
abbrev Rule : Type _ :=
  (V : Finset ℕ) → RankedTerm Symbol → RankedTerm Symbol → (E.RenamingClass V →₀ k)

/-- `R` is a *substitution rule* (Paper II at main c21fa109, Definition 3.41, ALG-191): for every
equation `s ≐ t` between ranked terms and every finite `V` that holds its variables,
`R^V_{s,t}` is a combination of unifiers of `s ≐ t` on `V` that depends on `s` and `t` only
modulo `E`; and it is invariant under renaming the variables of `V`, symmetric in `s` and `t`,
and independent of the rest. -/
structure Rule.IsSubstitutionRule (R : E.Rule k) : Prop where
  /-- `R^V_{s,t}` is a combination of unifiers of `s ≐ t` on `V`. -/
  unifies ⦃V : Finset ℕ⦄ ⦃s t : RankedTerm Symbol⦄ : IsEquationOn ar V s t →
    ∀ c ∈ (R V s t).support, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧ E.Unifies [(s, t)] θ
  /-- It depends on `s` and `t` only modulo `E`. -/
  eqv ⦃V : Finset ℕ⦄ ⦃s t s' t' : RankedTerm Symbol⦄ : IsEquationOn ar V s t →
    IsEquationOn ar V s' t' → E.Eqv s s' → E.Eqv t t' → R V s' t' = R V s t
  /-- It is invariant under renaming the variables of `V` by a permutation `σ`. -/
  rename (σ : Equiv.Perm ℕ) ⦃V : Finset ℕ⦄ ⦃s t : RankedTerm Symbol⦄ : IsEquationOn ar V s t →
    R (V.map σ.toEmbedding) (subst (fun x => .var (σ x)) s) (subst (fun x => .var (σ x)) t) =
      (R V s t).mapDomain (renameClass σ)
  /-- It is symmetric in `s` and `t`. -/
  symm ⦃V : Finset ℕ⦄ ⦃s t : RankedTerm Symbol⦄ : IsEquationOn ar V s t → R V t s = R V s t
  /-- It is independent of the rest: for `W` disjoint from `V`, `R^{V ∪ W}_{s,t}` is `R^V_{s,t}`
  with each unifier extended by the identity on `W`. -/
  extend ⦃V W : Finset ℕ⦄ ⦃s t : RankedTerm Symbol⦄ : Disjoint V W → IsEquationOn ar V s t →
    R (V ∪ W) s t = (R V s t).mapDomain (extendClass W)

/-- The contraction by a rule `R` of the configuration of a ranked list `M`, with its variables in
`V`, along the pair of the positions `p` and `q`: `Σ_θ R^V_{s,t}(θ) [Lθ]`, for the arguments `s`
and `t` at `p` and `q` and the list `L` of the other positions. -/
noncomputable def Rule.contractPair [DecidableEq Pos] (R : E.Rule k) {V : Finset ℕ}
    (M : RankedList Symbol Pos) (hM : M.Ranked ar) (hV : M.vars ⊆ V) (p q : Pos) :
    RankedConfiguration E Pos →₀ k :=
  (R V (M.item p).arg (M.item q).arg).mapDomain
    (instClass (M.sdiff {p, q}) (hM.sdiff _) ((M.vars_sdiff_subset _).trans hV))

/-- **(H1)** for a rule (Paper II at main c21fa109, Definition 3.41, ALG-191): `R^V_{x,t} =
[{x ↦ t}]`, for a variable `x` and a ranked term `t` without `x`. -/
def Rule.Eliminates (R : E.Rule k) : Prop :=
  ∀ ⦃V : Finset ℕ⦄ ⦃x : ℕ⦄ ⦃t : RankedTerm Symbol⦄ (ht : RespectsArity ar t), x ∈ V →
    RankedTerm.vars t ⊆ V → x ∉ RankedTerm.vars t →
      R V (.var x) t = Finsupp.single (Quot.mk _ (RankedSubst.single x t ht)) 1

/-- **(H2)** for a rule (Paper II at main c21fa109, Definition 3.41, ALG-191): `R^V_{x,x} = [id]`,
for a variable `x`. -/
def Rule.Deletes (R : E.Rule k) : Prop :=
  ∀ ⦃V : Finset ℕ⦄ ⦃x : ℕ⦄, x ∈ V →
    R V (.var x) (.var x) = Finsupp.single (Quot.mk _ RankedSubst.id) 1

/-- `R` is an *indicator rule* (Paper II at main c21fa109, Definition 3.41, ALG-191): for every
equation `s ≐ t` between ranked terms and every finite `V` that holds its variables, `R^V_{s,t}` is
a combination of unifiers of `s ≐ t` on `V` whose count `χ_R` is the indicator function of
`Sol^V(s ≐ t)`. -/
def Rule.IsIndicatorRule (R : E.Rule k) : Prop :=
  ∀ ⦃V : Finset ℕ⦄ ⦃s t : RankedTerm Symbol⦄, IsEquationOn ar V s t →
    (∀ c ∈ (R V s t).support, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧ E.Unifies [(s, t)] θ) ∧
      ∀ η, E.chiComb k V (R V s t) η = (E.Sol V [(s, t)]).indicator 1 η

/-- Under property (F), an indicator rule exists. -/
theorem exists_isIndicatorRule (hF : E.PropertyF k) : ∃ R : E.Rule k, R.IsIndicatorRule := by
  classical
  refine ⟨fun V s t => if h : IsEquationOn ar V s t then
    Classical.choose (hF s t h.left h.right V h.vars_left h.vars_right) else 0,
    fun V s t h => ?_⟩
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (hF s t h.left h.right V h.vars_left h.vars_right)

/-- Under count-faithfulness, two indicator rules agree: the combination with the count of the
indicator function is unique, and the indicator rule takes it. -/
theorem Rule.IsIndicatorRule.unique (hc : E.CountFaithful k) {R R' : E.Rule k}
    (hR : R.IsIndicatorRule) (hR' : R'.IsIndicatorRule) {V : Finset ℕ}
    {s t : RankedTerm Symbol} (h : IsEquationOn ar V s t) : R V s t = R' V s t := by
  refine sub_eq_zero.1 (hc V _ fun η => ?_)
  rw [map_sub, Pi.sub_apply, (hR h).2 η, (hR' h).2 η, sub_self]

end EquationalTheory

/-! ## Contraction by a rule -/

namespace LinearContractionSystem

variable [DecidableEq Pos]
  (K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos))

/-- `K` *contracts by* the rule `R` (Paper II at main c21fa109, Definition 3.41, ALG-191): it
contracts the configuration of each ranked list `M` along each pair `{p, q}` to
`Σ_θ R^V_{s,t}(θ) [Lθ]` (`Rule.contractPair`), for every finite set `V` that holds the variables
of `M`. A *staged substitution rule* is a system that contracts by a substitution rule and satisfies
(C4) (`Staged`). -/
def ContractsByRule (R : E.Rule k) : Prop :=
  ∀ ⦃M : RankedList Symbol Pos⦄ (hM : M.Ranked ar) ⦃p q : Pos⦄,
    K.IsPair (RankedConfiguration.mk M hM) s(p, q) → ∀ ⦃V : Finset ℕ⦄ (hV : M.vars ⊆ V),
      K.contract (RankedConfiguration.mk M hM) {s(p, q)} = R.contractPair M hM hV p q

variable {K}

/-- A system that contracts by a substitution rule contracts by unifiers (Paper II at main
c21fa109, Definition 3.41, ALG-191). -/
theorem contractsByUnifiers_of_contractsByRule (hK : K.OnRankedLists) {R : E.Rule k}
    (hR : R.IsSubstitutionRule) (h : K.ContractsByRule R) : K.ContractsByUnifiers := by
  classical
  intro M hM p q hP D hD
  have hp : p ∈ M.positions := by
    have hp' := hP.2.1 p (Sym2.mem_mk_left p q)
    rwa [hK.positions_eq, positions_mk] at hp'
  have hq : q ∈ M.positions := by
    have hq' := hP.2.1 q (Sym2.mem_mk_right p q)
    rwa [hK.positions_eq, positions_mk] at hq'
  rw [h hM hP (Finset.Subset.refl _), EquationalTheory.Rule.contractPair] at hD
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hD)
  obtain ⟨θ, rfl, hθ⟩ := hR.unifies
    ⟨hM p hp, hM q hq, RankedList.vars_subset hp, RankedList.vars_subset hq⟩ c hc
  exact ⟨θ, hθ _ (List.mem_singleton_self _), rfl⟩

/-- A system that contracts by a rule with (H1) satisfies (H1) of Remark 3.21. -/
theorem eliminates_of_contractsByRule (hK : K.OnRankedLists) {R : E.Rule k}
    (h : K.ContractsByRule R) (hR : R.Eliminates) : K.EliminatesRanked := by
  intro M hM p q s a x t ht hp hq hpq hip hiq hx
  have hxM : x ∈ M.vars := RankedList.vars_subset hp (by simp [hip])
  have htM : RankedTerm.vars t ⊆ M.vars := by
    have h' := RankedList.vars_subset (L := M) hq
    rwa [hiq] at h'
  rw [h hM (hK.isPair hp hq hpq (by rw [hip]) (by rw [hiq])) (Finset.Subset.refl _),
    EquationalTheory.Rule.contractPair]
  simp only [hip, hiq]
  rw [hR ht hxM htM hx, Finsupp.mapDomain_single]
  rfl

/-- A system that contracts by a rule with (H2) satisfies (H2) of Remark 3.21. -/
theorem deletes_of_contractsByRule (hK : K.OnRankedLists) {R : E.Rule k}
    (h : K.ContractsByRule R) (hR : R.Deletes) : K.DeletesRanked := by
  intro M hM p q s a x hp hq hpq hip hiq
  have hxM : x ∈ M.vars := RankedList.vars_subset hp (by simp [hip])
  rw [h hM (hK.isPair hp hq hpq (by rw [hip]) (by rw [hiq])) (Finset.Subset.refl _),
    EquationalTheory.Rule.contractPair]
  simp only [hip, hiq]
  rw [hR hxM, Finsupp.mapDomain_single, instClass_mk, inst_id]

end LinearContractionSystem

end Contraction
