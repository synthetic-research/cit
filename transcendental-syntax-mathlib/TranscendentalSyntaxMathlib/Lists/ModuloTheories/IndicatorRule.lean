import TranscendentalSyntaxMathlib.Lists.ModuloTheories.GroundMatching
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.Rules

/-!
# The indicator rule is forced

Paper II (Algebra) at main c21fa109, Theorem 3.42(2) and the direction of Theorem 3.42(3) from a
contraction to the rule (*The indicator rule*, ALG-192), and the same direction of Theorem 3.46(1)
(*Idempotency and units*, ALG-204), under (A2), for a linear contraction system on ranked lists
modulo `E` (`LinearContractionSystem.OnRankedLists`) with infinitely many positions that contracts
by unifiers and satisfies (C3), (C4), (H1) and (H2).

* `indicator_of_contractsByUnifiers`: Theorem 3.42(2), for a ranked list `C` with a pair of
  literals and, for each variable `x` of `V`, a position with the argument `x`, whatever its head,
  such as Paper II's list `[a^+(s), a^-(t), b_1^+(x_1), …, b_n^+(x_n)]`. The contraction of `C`
  along the pair is `Σ_θ R(θ) [Lθ]`, for the list `L` of its other positions and a unique
  combination `R` of unifiers on `V` up to renaming (`instClass_injective`); `χ_R` is the
  indicator function of the solutions; and, for every rule `I` that the system contracts by,
  `R = I^V_{s,t}`: the last sentence of (2), where Paper II takes a staged substitution rule.
* `indicator_glue_halfPins`: the same for `C` followed by half-pins `f^+(x)` at new positions,
  where the pins count the factorisations (`contract_mul_pins`, by Theorem 3.42(1)); deleting
  the half-pins again by Lemma A.13(1) (`contract_sdiff_halfPins`) gives the theorem.
* `EquationalTheory.propertyF_of_contractsByUnifiers`: so `E` has property (F); in Theorem
  3.42(3), a contraction exists only when `E` has property (F), already under (A2) alone.
* `OnRankedLists.Exact`: the types of Proposition 3.17(2) (ALG-023), the signed symbols `f^s`, with
  `f^s` and `f^{s̄}` complementary, and one more type, complementary to none, for the plain terms.
  It is the setting of Paper II for ranked lists modulo `E`, not an extra hypothesis.
* `contractsByRule_of_countFaithful`: Theorem 3.46(1) for this direction: for a count-faithful
  theory under (A2), over any field, with these types, the system contracts by every indicator
  rule.
* `EquationalTheory.countFaithful_of_contractsByUnifiers`: under (A1), (A2) and (A4), over a field
  of characteristic `0`, such a system makes `E` count-faithful: Theorem 3.42(1) gives (A3), and
  Lemma A.10 (`EquationalTheory.countFaithful`) applies.
* `contractsByRule_of_isIndicatorRule`: so, under (A1), (A2) and (A4), with these types, the system
  contracts by every indicator rule; (A3) is not assumed.
* `contract_eq_of_countFaithful` and `contract_eq_of_contractsByUnifiers`: two such systems have
  the same contraction along every matching, so the contraction is unique, for a count-faithful
  theory and under (A1), (A2) and (A4).

The converse direction of Theorems 3.42(3) and 3.46(1) is in `IndicatorTheorem.lean`, and
(C1)-(C4) and (R) for the indicator rule are in `IndicatorAxioms.lean` and `IndicatorTheorem.lean`.

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `pos`, `neg` and `flip`; from
`Sources/RankedTerms.lean`, `RankedTerm.var`, `RankedTerm.app`, `subst` and `subst_var`. From this
package: from `ContractionSystems/ContractionSystem.lean`, `LinearContractionSystem` with `Compl`,
`mul`, `contract`, `IsPair`, `IsMatching` with `IsMatching.subset` and `isMatching_singleton`,
`Local` and `Staged`, and `pairSupport`; from `EquationalTheories/Terms.lean`, `vars`,
`mem_vars_subst` and `subst_subst`; from `EquationalTheories/Theories.lean`, `EquationalTheory`
with `Regular` and `eqv_subst_of_vars`, and `Eqv` with `Eqv.refl` and `Eqv.symm`; from
`EquationalTheories/Substitutions.lean`, `RankedSubst` with `respectsArity`, and `newVars` with
`mem_newVars`, and, in `EquationalTheory`, `Ground`, `rep` with `vars_rep` and `vars_subst_rep`,
`Unifies`, `Sol`, `RenamingClass`, `FreshConstants` and `RenamingsOfEquivalent`; from
`EquationalTheories/Counts.lean`, in `EquationalTheory`, `Factorises`, `chi`, `chiComb` with
`chiComb_apply`, `PropertyF`, `CountFaithful` and `countFaithful`; from `RankedLists.lean`,
`RankedItem` with `head` and `arg`, and `RankedList` with `positions`, `item`, `vars` with
`mem_vars`, `vars_subset`, `vars_glue_subset` and `vars_sdiff_subset`, `subst` with `arg_subst`,
`sdiff` with `positions_sdiff`, `glue` with `positions_glue`, `item_glue_of_mem` and
`item_glue_of_not_mem`, and `Ranked` with
`Ranked.subst`, `Ranked.sdiff` and `Ranked.glue`; from `Configurations.lean`,
`RankedConfiguration` with `ind`, `positions` with `positions_mk`, `typ_mk_of_mem`, `mk` with
`mk_eq_mk`, `mk_eq_mk_of_eqv` and `mk_eq_mk_of_eqOn`, `inst`, `sdiff`, and `instClass` with
`instClass_mk`; from `Unifiers.lean`, `EquationalTheory.UnifiesPairs`, and, in
`LinearContractionSystem`, `OnRankedLists` with `OnRankedLists.positions_eq`,
`OnRankedLists.typ_eq`, `OnRankedLists.isPair` and `OnRankedLists.isPair_inst`,
`ContractsByUnifiers`, `EliminatesRanked`, `DeletesRanked` and `exists_inst_of_mem_support`; from
`Rules.lean`, `IsEquationOn`, `EquationalTheory.Rule` with `Rule.contractPair` and
`Rule.IsIndicatorRule`, `EquationalTheory.exists_isIndicatorRule`, and
`LinearContractionSystem.ContractsByRule`; from `Pins.lean`, `subst_of_vars_eq_empty` and
`LinearContractionSystem.contract_pin`; from `PinIdentity.lean`, `exists_injective_notMem`,
`exists_pinPlaces`, `PinPlaces.injective_right`, `PinPlaces.left_ne_right` and
`PinPlaces.right_notMem`, `RankedList.halfPins` with `vars_halfPins`, `RankedList.pins` with
`vars_pins`, `RankedList.item_literals` and `RankedList.ranked_literals`, `pinPairs`, and, in
`LinearContractionSystem`, `OnRankedLists.isMatching_pinPairs`,
`notMem_pairSupport_of_isMatching`, `contract_sdiff_halfPins` and `contract_inst_eq_sum`; from
`GroundMatching.lean`, `GroundMatchingPairs`, `inst_glue_sdiff` and `positions_sdiff_pinPairs`,
`EquationalTheory.groundMatchingFinite_of_contractsByUnifiers`, and, in `LinearContractionSystem`,
`mul_inst_pins` and `contract_of_groundMatchingPairs`.

From Mathlib, the main notions only: `Infinite.natEmbedding`, `Quot.out`, `Nat.card_eq_finsetCard`,
`Set.indicator`, `Finsupp.mapDomain_comapDomain` and `Finsupp.mapDomain_injective`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {ar : Symbol → ℕ}
  {E : EquationalTheory Symbol ar} {Pos : Type v}

/-! ## Half-pins record the substitution -/

/-- **The arguments record the substitution** (Paper II at main c21fa109, the proof of Theorem
3.42(2), ALG-192): for a ranked list `Y` with its variables in `V` and, for each `x ∈ V`, a
position `r x` with the argument `x`, whatever its head, such as the half-pin `f^+(x)` or Paper
II's `b_i^+(x_i)`, the configurations `[Yθ]` determine the substitutions `θ` on `V` up to
renaming. -/
theorem instClass_injective {Y : RankedList Symbol Pos} (hY : Y.Ranked ar) {V : Finset ℕ}
    (hYV : Y.vars ⊆ V) {r : ℕ → Pos}
    (hplace : ∀ x ∈ V, r x ∈ Y.positions ∧ (Y.item (r x)).arg = .var x) :
    Function.Injective (instClass (E := E) Y hY hYV) := by
  intro c c' h
  obtain ⟨θ, rfl⟩ := Quot.exists_rep c
  obtain ⟨θ', rfl⟩ := Quot.exists_rep c'
  rw [instClass_mk, instClass_mk] at h
  obtain ⟨-, σ, hσ⟩ := mk_eq_mk.1 h
  refine Quot.sound ⟨⇑σ, σ.injective.injOn, fun x hx => ?_⟩
  have h' := (hσ (r x) (hplace x hx).1).2
  rw [RankedList.arg_subst, RankedList.arg_subst, (hplace x hx).2, subst_var, subst_var] at h'
  exact h'

variable [DecidableEq Pos]

namespace RankedList

/-- A ranked list followed by half-pins is ranked. -/
theorem Ranked.glue_halfPins {C : RankedList Symbol Pos} (hC : C.Ranked ar) (f : Symbol)
    (r : ℕ → Pos) (V : Finset ℕ) : (C.glue (halfPins f r V)).Ranked ar :=
  hC.glue (ranked_literals _ f r V fun _ => trivial)

/-- A list with its variables in `V`, followed by the half-pins on `V`, has its variables in `V`,
outside any set of positions. -/
theorem vars_glue_halfPins_subset {C : RankedList Symbol Pos} {V : Finset ℕ} (hV : C.vars ⊆ V)
    (f : Symbol) {r : ℕ → Pos} (hr : Function.Injective r) (S : Finset Pos) :
    ((C.glue (halfPins f r V)).sdiff S).vars ⊆ V := fun x hx => by
  have h := vars_glue_subset C _ (vars_sdiff_subset _ _ hx)
  rw [vars_halfPins hr] at h
  exact (Finset.mem_union.1 h).elim (fun h => hV h) id

/-- The half-pins after a list, outside a set of its positions, are at their places. -/
theorem halfPins_sdiff {C : RankedList Symbol Pos} {V : Finset ℕ} {f : Symbol} {r : ℕ → Pos}
    (hr : Function.Injective r) (hrC : ∀ x ∈ V, r x ∉ C.positions) {S : Finset Pos}
    (hS : S ⊆ C.positions) (x : ℕ) (hx : x ∈ V) :
    r x ∈ ((C.glue (halfPins f r V)).sdiff S).positions ∧
      ((C.glue (halfPins f r V)).sdiff S).item (r x) = ⟨some (.pos, f), .var x⟩ :=
  ⟨Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem r hx),
    fun h => hrC x hx (hS h)⟩, by
      show (C.glue (halfPins f r V)).item (r x) = _
      rw [item_glue_of_not_mem (hrC x hx), item_literals hr]⟩

end RankedList

namespace LinearContractionSystem

variable
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos)}

/-! ## Pins count factorisations -/

/-- **Pins count factorisations** (Paper II at main c21fa109, the proof of Theorem 3.42(2),
ALG-192): for a ranked list `Y` with its variables in `V` and the half-pins `f^+(x)` at `r x`, for
`x ∈ V`, and any substitution `θ`, the product of `[Yθ]` and the pins `f^-(xη)` at `r' x`
contracts along their pairs to `χ_θ(η) [Y'η]`, for the list `Y'` of the positions of `Y` outside
the half-pins. By Theorem 3.42(1), it is `Σ_γ [Y'θγ]`, over the factorisations `γ` of `η` through
`θ`, and `[Y'θγ] = [Y'η]` for each. -/
theorem contract_mul_pins [Infinite Pos] (hE : E.Regular) (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {Y : RankedList Symbol Pos} (hY : Y.Ranked ar) {V : Finset ℕ}
    (hYV : Y.vars ⊆ V) {f : Symbol} {r r' : ℕ → Pos} (hr : Function.Injective r)
    (hr' : Function.Injective r') (hrr' : ∀ x ∈ V, ∀ y ∈ V, r x ≠ r' y)
    (hhalf : ∀ x ∈ V, r x ∈ Y.positions ∧ Y.item (r x) = ⟨some (.pos, f), .var x⟩)
    (hr'Y : ∀ x ∈ V, r' x ∉ Y.positions) (θ : RankedSubst ar) (η : V → E.Ground) :
    K.contract (K.mul (inst Y hY θ) (RankedConfiguration.mk (RankedList.pins f r' V (E.rep η))
        (RankedList.ranked_literals _ f r' V (E.rep η).respectsArity))) (pinPairs r r' V) =
      Finsupp.single (inst (Y.sdiff (V.image r)) (hY.sdiff _) (E.rep η)) (E.chi V θ η : k) := by
  classical
  have hX := mul_inst_pins (f := f) hK hY hr' hr'Y θ η
  set P := RankedList.pins f r' V (E.rep η) with hPdef
  have hP : P.Ranked ar := RankedList.ranked_literals _ f r' V (E.rep η).respectsArity
  have hPvars : P.vars = ∅ := RankedList.vars_pins hr' f V fun x hx =>
    EquationalTheory.vars_rep η hx
  set Z := (Y.subst θ).glue P with hZdef
  have hZ : Z.Ranked ar := (hY.subst θ.respectsArity).glue hP
  have hZhalf : ∀ x ∈ V, r x ∈ Z.positions ∧ Z.item (r x) = ⟨some (.pos, f), θ x⟩ :=
    fun x hx => by
      have h₁ : r x ∈ (Y.subst θ).positions := (hhalf x hx).1
      refine ⟨Finset.mem_union_left _ h₁, ?_⟩
      rw [hZdef, RankedList.item_glue_of_mem h₁]
      show (⟨(Y.item (r x)).head, subst θ (Y.item (r x)).arg⟩ : RankedItem Symbol) = _
      rw [(hhalf x hx).2, subst_var]
  have hZpin : ∀ x ∈ V, r' x ∈ Z.positions ∧ Z.item (r' x) = ⟨some (.neg, f), E.rep η x⟩ :=
    fun x hx => by
      refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem r' hx), ?_⟩
      rw [hZdef, RankedList.item_glue_of_not_mem (L := Y.subst θ) (hr'Y x hx), hPdef,
        RankedList.item_literals hr']
  have harg : ∀ x ∈ V, (Z.item (r x)).arg = θ x ∧ (Z.item (r' x)).arg = E.rep η x :=
    fun x hx => ⟨by rw [(hZhalf x hx).2], by rw [(hZpin x hx).2]⟩
  have hQ : K.IsMatching (RankedConfiguration.mk Z hZ) (pinPairs r r' V) :=
    hK.isMatching_pinPairs hr hr' hrr' (fun x hx => ⟨(hZhalf x hx).1, by rw [(hZhalf x hx).2]⟩)
      fun x hx => ⟨(hZpin x hx).1, by rw [(hZpin x hx).2]⟩
  have hg : GroundMatchingPairs Z (pinPairs r r' V) := by
    intro Q hQ'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ'
    refine ⟨r x, r' x, .pos, f, Sym2.eq_swap, by rw [(hZhalf x hx).2],
      by rw [(hZpin x hx).2]; rfl, ?_⟩
    rw [(harg x hx).2]
    exact EquationalTheory.vars_rep η hx
  -- the variables of `Z` are the new variables of `θ`
  have hZV : Z.vars = RankedSubst.newVars V θ := by
    ext z
    constructor
    · intro hz
      obtain ⟨o, ho, hzo⟩ := RankedList.mem_vars.1 hz
      rcases Finset.mem_union.1 ho with ho | ho
      · rw [hZdef, RankedList.item_glue_of_mem ho, RankedList.arg_subst] at hzo
        obtain ⟨y, hy, hzy⟩ := RankedTerm.mem_vars_subst.1 hzo
        exact RankedSubst.mem_newVars.2 ⟨y, hYV (RankedList.vars_subset (L := Y) ho hy), hzy⟩
      · have ho' : o ∉ (Y.subst θ).positions := fun h => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
          exact hr'Y y hy h
        rw [hZdef, RankedList.item_glue_of_not_mem ho'] at hzo
        have h := RankedList.vars_subset ho hzo
        rw [hPvars] at h
        exact absurd h (Finset.notMem_empty z)
    · intro hz
      obtain ⟨x, hx, hzx⟩ := RankedSubst.mem_newVars.1 hz
      exact RankedList.mem_vars.2 ⟨r x, (hZhalf x hx).1, by rw [(harg x hx).1]; exact hzx⟩
  have hvars : ∀ z ∈ Z.vars, ∃ Q ∈ pinPairs r r' V, ∃ o ∈ Q,
      z ∈ RankedTerm.vars (Z.item o).arg := by
    intro z hz
    rw [hZV] at hz
    obtain ⟨x, hx, hzx⟩ := RankedSubst.mem_newVars.1 hz
    exact ⟨_, Finset.mem_image_of_mem _ hx, r x, Sym2.mem_mk_right _ _, by
      rw [(harg x hx).1]; exact hzx⟩
  obtain ⟨S, hS, hcon⟩ := contract_of_groundMatchingPairs hE hK hU h3 h4 hH1 hH2 hZ hQ hg hvars hZV
  -- the solutions of the pins are the factorisations of `η` through `θ`
  have hmem : ∀ γ, γ ∈ S ↔ E.Factorises V θ η γ := by
    intro γ
    rw [← Finset.mem_coe, hS]
    show E.UnifiesPairs Z (pinPairs r r' V) (E.rep γ) ↔ _
    constructor
    · intro h x hx
      have h' := h _ (Finset.mem_image_of_mem _ hx) (r x) (Sym2.mem_mk_right _ _) (r' x)
        (Sym2.mem_mk_left _ _)
      rwa [(harg x hx).1, (harg x hx).2,
        subst_of_vars_eq_empty (EquationalTheory.vars_rep η hx)] at h'
    · intro h Q hQ' o ho o' ho'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ'
      have hη := subst_of_vars_eq_empty (EquationalTheory.vars_rep η hx) (E.rep γ)
      rcases Sym2.mem_iff.1 ho with rfl | rfl <;> rcases Sym2.mem_iff.1 ho' with rfl | rfl
      · exact EquationalTheory.Eqv.refl _
      · rw [(harg x hx).1, (harg x hx).2, hη]
        exact (h x hx).symm
      · rw [(harg x hx).1, (harg x hx).2, hη]
        exact h x hx
      · exact EquationalTheory.Eqv.refl _
  have hcard : S.card = E.chi V θ η := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem)
  -- each solution leaves `[Y'η]`
  have hrest : ∀ ρ ∈ S, (inst (Z.sdiff (pairSupport (pinPairs r r' V))) (hZ.sdiff _) (E.rep ρ) :
      RankedConfiguration E Pos) = inst (Y.sdiff (V.image r)) (hY.sdiff _) (E.rep η) := by
    intro ρ hρ
    have hρ' := (hmem ρ).1 hρ
    have hpos : (Z.sdiff (pairSupport (pinPairs r r' V))).positions =
        (Y.sdiff (V.image r)).positions := positions_sdiff_pinPairs hr'Y θ (E.rep η)
    refine mk_eq_mk_of_eqv hpos fun o ho => ?_
    have hoY : o ∈ Y.positions := by
      have h : o ∈ (Z.sdiff (pairSupport (pinPairs r r' V))).positions := ho
      rw [hpos] at h
      exact (Finset.mem_sdiff.1 h).1
    have hZo : Z.item o = ⟨(Y.item o).head, subst θ (Y.item o).arg⟩ := by
      rw [hZdef, RankedList.item_glue_of_mem (L := Y.subst θ) hoY]
      rfl
    show (Y.item o).head = (Z.item o).head ∧
      E.Eqv (subst (E.rep η) (Y.item o).arg) (subst (E.rep ρ) (Z.item o).arg)
    rw [hZo]
    refine ⟨rfl, ?_⟩
    show E.Eqv (subst (E.rep η) (Y.item o).arg) (subst (E.rep ρ) (subst θ (Y.item o).arg))
    rw [RankedTerm.subst_subst]
    exact EquationalTheory.eqv_subst_of_vars _ fun y hy =>
      (hρ' y (hYV (RankedList.vars_subset hoY hy))).symm
  have hsum : (∑ ρ ∈ S, Finsupp.single (inst (Z.sdiff (pairSupport (pinPairs r r' V)))
      (hZ.sdiff _) (E.rep ρ)) (1 : k)) =
      ∑ _ρ ∈ S, Finsupp.single (inst (Y.sdiff (V.image r)) (hY.sdiff _) (E.rep η)) (1 : k) :=
    Finset.sum_congr rfl fun ρ hρ => by rw [hrest ρ hρ]
  rw [hX, hcon, hsum, Finset.sum_const, hcard, Finsupp.smul_single, nsmul_eq_mul, mul_one]

/-! ## Theorem 3.42(2) -/

/-- **The coefficients count solutions, with half-pins** (Paper II at main c21fa109, the proof of
Theorem 3.42(2), ALG-192): under (A2), for a linear contraction system on ranked lists modulo `E`
with infinitely many positions that contracts by unifiers and satisfies (C3), (C4), (H1) and (H2),
take a ranked list `C` with a pair `{p, q}` of literals `a^s(s₀)` and `a^{s̄}(t₀)`, a finite set `V`
of variables that holds those of `C`, and the list `C⁺` of `C` followed by half-pins `f^+(x)` at new
positions `r x`, for `x ∈ V`. The contraction of `C⁺` along `{p, q}` is `Σ_θ R(θ) [L⁺θ]`, for the
list `L⁺` of the other positions of `C⁺`, with a unique combination `R` of substitutions on `V` up
to renaming, which are unifiers of `s₀ ≐ t₀`; `χ_R` is the indicator function of `Sol^V(s₀ ≐ t₀)`;
and a system that contracts by a rule `I` has `R = I^V_{s₀,t₀}`.

Pin each variable `x` to `xη`: the pin identity of `PinIdentity.lean` gives `[Cη]/{p, q}` as
`Σ_θ R(θ)` times the contraction of `[L⁺θ]` with the pins, which is `χ_θ(η) [Lη]`
(`contract_mul_pins`); and `[Cη]/{p, q}` is `[Lη]` or `0` as `η` solves the equation or not, by
Lemma A.12. Theorem 3.42(2) itself, on Paper II's list with its own literals `b_i^+(x_i)`, is
`indicator_of_contractsByUnifiers`, which deletes these half-pins again. -/
theorem indicator_glue_halfPins [Infinite Pos] (hE : E.Regular) (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {C : RankedList Symbol Pos} (hC : C.Ranked ar) {p q : Pos}
    (hp : p ∈ C.positions) (hq : q ∈ C.positions) (hpq : p ≠ q) {s : Sign} {a : Symbol}
    (hip : (C.item p).head = some (s, a)) (hiq : (C.item q).head = some (s.flip, a))
    {V : Finset ℕ} (hV : C.vars ⊆ V) (f : Symbol) {r : ℕ → Pos} (hr : Function.Injective r)
    (hrC : ∀ x ∈ V, r x ∉ C.positions) :
    ∃ R : E.RenamingClass V →₀ k,
      K.contract (RankedConfiguration.mk _ (hC.glue_halfPins f r V)) {s(p, q)} =
          R.mapDomain (instClass _ ((hC.glue_halfPins f r V).sdiff {p, q})
            (RankedList.vars_glue_halfPins_subset hV f hr {p, q})) ∧
        (∀ R' : E.RenamingClass V →₀ k,
          K.contract (RankedConfiguration.mk _ (hC.glue_halfPins f r V)) {s(p, q)} =
            R'.mapDomain (instClass _ ((hC.glue_halfPins f r V).sdiff {p, q})
              (RankedList.vars_glue_halfPins_subset hV f hr {p, q})) → R' = R) ∧
        (∀ c ∈ R.support, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧
          E.Unifies [((C.item p).arg, (C.item q).arg)] θ) ∧
        (∀ η, E.chiComb k V R η = (E.Sol V [((C.item p).arg, (C.item q).arg)]).indicator 1 η) ∧
        ∀ I : E.Rule k, K.ContractsByRule I → I V (C.item p).arg (C.item q).arg = R := by
  classical
  have hH : (RankedList.halfPins f r V).Ranked ar :=
    RankedList.ranked_literals _ f r V fun _ => trivial
  have hC' := hC.glue_halfPins f r V
  have hL := hC'.sdiff {p, q}
  have hLV := RankedList.vars_glue_halfPins_subset hV f hr {p, q}
  have hpqC : ({p, q} : Finset Pos) ⊆ C.positions := by
    intro o ho
    rcases Finset.mem_insert.1 ho with rfl | ho
    · exact hp
    · rw [Finset.mem_singleton.1 ho]
      exact hq
  have hinj : Function.Injective (instClass (E := E) _ hL hLV) :=
    instClass_injective hL hLV fun x hx => by
      obtain ⟨h₁, h₂⟩ := RankedList.halfPins_sdiff hr hrC hpqC x hx
      exact ⟨h₁, by rw [h₂]⟩
  have hip' : (C.glue (RankedList.halfPins f r V)).item p = C.item p :=
    RankedList.item_glue_of_mem hp
  have hiq' : (C.glue (RankedList.halfPins f r V)).item q = C.item q :=
    RankedList.item_glue_of_mem hq
  have hP : K.IsPair (RankedConfiguration.mk _ hC') s(p, q) :=
    hK.isPair (Finset.mem_union_left _ hp) (Finset.mem_union_left _ hq) hpq
      (by rw [hip']; exact hip) (by rw [hiq']; exact hiq)
  -- every configuration of the contraction is `[L⁺θ]`, for a unifier `θ`
  have hsupp : ∀ D ∈ (K.contract (RankedConfiguration.mk _ hC') {s(p, q)}).support,
      ∃ θ : RankedSubst ar, E.Unifies [((C.item p).arg, (C.item q).arg)] θ ∧
        D = instClass _ hL hLV (Quot.mk _ θ) := by
    intro D hD
    obtain ⟨θ, hθ, rfl⟩ := hU hC' hP D hD
    refine ⟨θ, fun e he => ?_, rfl⟩
    rw [List.mem_singleton.1 he]
    rw [hip', hiq'] at hθ
    exact hθ
  obtain ⟨R, hR⟩ : ∃ R : E.RenamingClass V →₀ k,
      K.contract (RankedConfiguration.mk _ hC') {s(p, q)} = R.mapDomain (instClass _ hL hLV) :=
    ⟨_, (Finsupp.mapDomain_comapDomain _ hinj _ fun D hD => by
      obtain ⟨θ, -, rfl⟩ := hsupp D hD
      exact ⟨_, rfl⟩).symm⟩
  refine ⟨R, hR, fun R' hR' => Finsupp.mapDomain_injective hinj (hR'.symm.trans hR), ?_, ?_, ?_⟩
  · -- the classes of `R` are those of unifiers
    intro c hc
    have hc' : instClass _ hL hLV c ∈
        (K.contract (RankedConfiguration.mk _ hC') {s(p, q)}).support := by
      rw [hR, Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective hinj]
      exact Finsupp.mem_support_iff.1 hc
    obtain ⟨θ, hθ, hθc⟩ := hsupp _ hc'
    exact ⟨θ, (hinj hθc).symm, hθ⟩
  · -- the counts
    intro η
    obtain ⟨r', hrr⟩ := exists_pinPlaces C.positions V hr hrC
    have hN : K.IsMatching (RankedConfiguration.mk C hC) {s(p, q)} :=
      isMatching_singleton _ (hK.isPair hp hq hpq hip hiq)
    set E₀ : RankedConfiguration E Pos := inst (C.sdiff {p, q}) (hC.sdiff _) (E.rep η) with hE₀
    set Pc : RankedConfiguration E Pos := RankedConfiguration.mk
      (RankedList.pins f r' V (E.rep η))
      (RankedList.ranked_literals _ f r' V (E.rep η).respectsArity) with hPc
    have hid : K.contract (inst C hC (E.rep η)) {s(p, q)} =
        (R.mapDomain (instClass _ hL hLV)).sum fun D a =>
          a • K.contract (K.mul D Pc) (pinPairs r r' V) := by
      rw [← hR]
      exact contract_inst_eq_sum hK h3 h4 hH1 hC hN f hrr η
    -- the left side, by Lemma A.12
    have hipη : (C.subst (E.rep η)).item p = ⟨some (s, a), subst (E.rep η) (C.item p).arg⟩ := by
      show (⟨(C.item p).head, subst (E.rep η) (C.item p).arg⟩ : RankedItem Symbol) = _
      rw [hip]
    have hiqη : (C.subst (E.rep η)).item q =
        ⟨some (s.flip, a), subst (E.rep η) (C.item q).arg⟩ := by
      show (⟨(C.item q).head, subst (E.rep η) (C.item q).arg⟩ : RankedItem Symbol) = _
      rw [hiq]
    have hlhs : K.contract (inst C hC (E.rep η)) {s(p, q)} =
        if E.Eqv (subst (E.rep η) (C.item p).arg) (subst (E.rep η) (C.item q).arg) then
          Finsupp.single E₀ 1 else 0 :=
      contract_pin hK hU h4 hH1 hH2 (hC.subst (E.rep η).respectsArity) hp hq hpq hipη hiqη
        (EquationalTheory.vars_subst_rep η ((RankedList.vars_subset hp).trans hV))
        (EquationalTheory.vars_subst_rep η ((RankedList.vars_subset hq).trans hV))
    -- the right side, by the pins
    have hr'L : ∀ x ∈ V, r' x ∉ ((C.glue (RankedList.halfPins f r V)).sdiff {p, q}).positions :=
      fun x hx h => by
        rcases Finset.mem_union.1 (Finset.mem_sdiff.1 h).1 with h' | h'
        · exact hrr.right_notMem x hx h'
        · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h'
          exact hrr.left_ne_right y hy x hx hyx
    have hdC : Disjoint C.positions (RankedList.halfPins f r V).positions :=
      Finset.disjoint_left.2 fun o ho ho' => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ho'
        exact hrC x hx ho
    have hpin : ∀ c : E.RenamingClass V, K.contract (K.mul (instClass _ hL hLV c) Pc)
        (pinPairs r r' V) = Finsupp.single E₀ (E.chi V (Quot.out c) η : k) := by
      intro c
      have hc : instClass _ hL hLV c = inst _ hL (Quot.out c) :=
        (congrArg (instClass _ hL hLV) (Quot.out_eq c)).symm
      rw [hc, hPc, contract_mul_pins hE hK hU h3 h4 hH1 hH2 hL hLV hr hrr.injective_right
        hrr.left_ne_right (RankedList.halfPins_sdiff hr hrC hpqC) hr'L (Quot.out c) η]
      congr 1
      exact inst_glue_sdiff hC hH hdC {p, q} (E.rep η)
    rw [Finsupp.sum_mapDomain_index (h := fun D a => a • K.contract (K.mul D Pc) (pinPairs r r' V))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)] at hid
    simp only [hpin, Finsupp.smul_single, smul_eq_mul] at hid
    have hrhs : (R.sum fun c a => Finsupp.single E₀ (a * (E.chi V (Quot.out c) η : k))) =
        Finsupp.single E₀ (E.chiComb k V R η) := by
      rw [EquationalTheory.chiComb_apply, Finsupp.single_finsetSum]
      rfl
    rw [hlhs, hrhs] at hid
    have hsol : η ∈ E.Sol V [((C.item p).arg, (C.item q).arg)] ↔
        E.Eqv (subst (E.rep η) (C.item p).arg) (subst (E.rep η) (C.item q).arg) := by
      show E.Unifies _ (E.rep η) ↔ _
      simp [EquationalTheory.Unifies]
    rw [Set.indicator_apply, Pi.one_apply]
    by_cases hc : E.Eqv (subst (E.rep η) (C.item p).arg) (subst (E.rep η) (C.item q).arg)
    · rw [ite_eq_left hc] at hid
      rw [ite_eq_left (hsol.2 hc)]
      exact (Finsupp.single_injective E₀ hid).symm
    · rw [ite_eq_right hc] at hid
      rw [ite_eq_right fun h => hc (hsol.1 h)]
      exact Finsupp.single_eq_zero.1 hid.symm
  · -- a system that contracts by a rule
    intro I hI
    have hVC' : (C.glue (RankedList.halfPins f r V)).vars ⊆ V := fun x hx => by
      have h := RankedList.vars_glue_subset C _ hx
      rw [RankedList.vars_halfPins hr] at h
      exact (Finset.mem_union.1 h).elim (fun h => hV h) id
    have h := hI hC' hP hVC'
    rw [EquationalTheory.Rule.contractPair, hip', hiq'] at h
    exact Finsupp.mapDomain_injective hinj (h.symm.trans hR)

/-- **The coefficients count solutions, on Paper II's list** (Paper II at main c21fa109, Theorem
3.42(2), ALG-192): under (A2), for a linear contraction system on ranked lists modulo `E` with
infinitely many positions that contracts by unifiers and satisfies (C3), (C4), (H1) and (H2), take
a ranked list `C` with a pair `{p, q}` of literals `a^s(s₀)` and `a^{s̄}(t₀)`, a finite set `V` of
variables that holds those of `C`, and, for each `x ∈ V`, a position `u x` of `C` outside the pair
with the argument `x`, whatever its head. The contraction of `C` along `{p, q}` is
`Σ_θ R(θ) [Lθ]`, for the list `L` of the other positions of `C`, with a unique combination `R` of
substitutions on `V` up to renaming, which are unifiers of `s₀ ≐ t₀`; `χ_R` is the indicator
function of `Sol^V(s₀ ≐ t₀)`; and a system that contracts by a rule `I` has `R = I^V_{s₀,t₀}`.

Paper II's list `[a^+(s), a^-(t), b_1^+(x_1), …, b_n^+(x_n)]` is such a list, with `u x_i` the
position of `b_i^+(x_i)`; the symbols `b_i` need not be distinct. Add half-pins `f^+(x)` at new
positions (`indicator_glue_halfPins`), and delete them again by Lemma A.13(1)
(`contract_sdiff_halfPins`, without (H2)): each `[L⁺θ]` becomes `[Lθ]`, and the arguments `x` at
the positions `u x` still tell the classes apart (`instClass_injective`). -/
theorem indicator_of_contractsByUnifiers [Infinite Pos] (hE : E.Regular) (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {C : RankedList Symbol Pos} (hC : C.Ranked ar) {p q : Pos}
    (hp : p ∈ C.positions) (hq : q ∈ C.positions) (hpq : p ≠ q) {s : Sign} {a : Symbol}
    (hip : (C.item p).head = some (s, a)) (hiq : (C.item q).head = some (s.flip, a))
    {V : Finset ℕ} (hV : C.vars ⊆ V) {u : ℕ → Pos}
    (hu : ∀ x ∈ V, u x ∈ C.positions ∧ u x ≠ p ∧ u x ≠ q ∧ (C.item (u x)).arg = .var x) :
    ∃ R : E.RenamingClass V →₀ k,
      K.contract (RankedConfiguration.mk C hC) {s(p, q)} =
          R.mapDomain (instClass _ (hC.sdiff {p, q}) ((C.vars_sdiff_subset _).trans hV)) ∧
        (∀ R' : E.RenamingClass V →₀ k,
          K.contract (RankedConfiguration.mk C hC) {s(p, q)} =
            R'.mapDomain (instClass _ (hC.sdiff {p, q}) ((C.vars_sdiff_subset _).trans hV)) →
              R' = R) ∧
        (∀ c ∈ R.support, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧
          E.Unifies [((C.item p).arg, (C.item q).arg)] θ) ∧
        (∀ η, E.chiComb k V R η = (E.Sol V [((C.item p).arg, (C.item q).arg)]).indicator 1 η) ∧
        ∀ I : E.Rule k, K.ContractsByRule I → I V (C.item p).arg (C.item q).arg = R := by
  classical
  obtain ⟨r, hr, hrC⟩ := exists_injective_notMem C.positions
  obtain ⟨R, hR, -, hRu, hRχ, hRI⟩ := indicator_glue_halfPins (k := k) hE hK hU h3 h4 hH1 hH2
    hC hp hq hpq hip hiq hV a hr fun x _ => hrC x
  have hH : (RankedList.halfPins a r V).Ranked ar :=
    RankedList.ranked_literals _ a r V fun _ => trivial
  have hC' := hC.glue_halfPins a r V
  have hdC : Disjoint C.positions (RankedList.halfPins a r V).positions :=
    Finset.disjoint_left.2 fun o ho ho' => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ho'
      exact hrC x ho
  have hN : K.IsMatching (RankedConfiguration.mk _ hC') {s(p, q)} :=
    isMatching_singleton _ (hK.isPair (Finset.mem_union_left _ hp) (Finset.mem_union_left _ hq)
      hpq (by rw [RankedList.item_glue_of_mem hp]; exact hip)
      (by rw [RankedList.item_glue_of_mem hq]; exact hiq))
  -- delete the half-pins again, by Lemma A.13(1)
  have hdel := contract_sdiff_halfPins hK hU h3 h4 hH1 hC' hN (T := V.image r)
    (fun o ho => Finset.mem_union_right _ ho)
    (fun P hP o ho h => by
      rw [Finset.mem_singleton.1 hP] at ho
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
      rcases Sym2.mem_iff.1 ho with h' | h'
      · exact hrC x (by rw [h']; exact hp)
      · exact hrC x (by rw [h']; exact hq))
    (fun o ho => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ho
      exact ⟨a, by rw [RankedList.item_glue_of_not_mem (hrC x), RankedList.item_literals hr]⟩)
  have hpos : ∀ o, o ∈ ((C.glue (RankedList.halfPins a r V)).sdiff (V.image r)).positions ↔
      o ∈ C.positions := fun o => by
    simp only [RankedList.positions_sdiff, RankedList.positions_glue, Finset.mem_sdiff,
      Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun h => ⟨Or.inl h, fun h' => Finset.disjoint_left.1 hdC h h'⟩⟩
  have hCT : (RankedConfiguration.mk ((C.glue (RankedList.halfPins a r V)).sdiff (V.image r))
      (hC'.sdiff (V.image r)) : RankedConfiguration E Pos) = RankedConfiguration.mk C hC :=
    mk_eq_mk_of_eqOn (Finset.ext hpos) fun o ho =>
      (RankedList.item_glue_of_mem ((hpos o).1 ho)).symm
  have hL₀ := hC.sdiff {p, q}
  have hL₀V : (C.sdiff {p, q}).vars ⊆ V := (C.vars_sdiff_subset _).trans hV
  -- deleting the half-pins turns `[L⁺θ]` into `[Lθ]`
  have hcomp : (fun D : RankedConfiguration E Pos => D.sdiff (V.image r)) ∘
      instClass _ (hC'.sdiff {p, q}) (RankedList.vars_glue_halfPins_subset hV a hr {p, q}) =
        instClass _ hL₀ hL₀V := by
    funext c
    obtain ⟨θ, rfl⟩ := Quot.exists_rep c
    exact inst_glue_sdiff hC hH hdC {p, q} θ
  have hmain : K.contract (RankedConfiguration.mk C hC) {s(p, q)} =
      R.mapDomain (instClass _ hL₀ hL₀V) := by
    rw [← hCT, hdel, hR, ← Finsupp.mapDomain_comp, hcomp]
  -- the arguments `x` at the positions `u x` tell the classes apart
  have hinj : Function.Injective (instClass (E := E) _ hL₀ hL₀V) :=
    instClass_injective hL₀ hL₀V (r := u) fun x hx =>
      ⟨Finset.mem_sdiff.2 ⟨(hu x hx).1, by
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact fun h => h.elim (hu x hx).2.1 (hu x hx).2.2.1⟩, (hu x hx).2.2.2⟩
  exact ⟨R, hmain, fun R' hR' => Finsupp.mapDomain_injective hinj (hR'.symm.trans hmain), hRu,
    hRχ, hRI⟩

/-- **Property (F)** (Paper II at main c21fa109, Theorem 3.42(2), ALG-192): under (A2), a linear
contraction system on ranked lists modulo `E` with infinitely many positions that contracts by
unifiers and satisfies (C3), (C4), (H1) and (H2) gives `E` property (F): for an equation
`s ≐ t`, take the list `[a^+(s), a^-(t)]`. Without symbols there is no ground term, and `0` has
the count of the empty indicator function. -/
theorem _root_.Contraction.EquationalTheory.propertyF_of_contractsByUnifiers [Infinite Pos]
    (hE : E.Regular) (hK : K.OnRankedLists) (hU : K.ContractsByUnifiers) (h3 : K.Local)
    (h4 : K.Staged) (hH1 : K.EliminatesRanked) (hH2 : K.DeletesRanked) : E.PropertyF k := by
  classical
  intro s t hs ht V hsV htV
  by_cases hSym : Nonempty Symbol
  · obtain ⟨a⟩ := hSym
    let e := Infinite.natEmbedding Pos
    have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    let C : RankedList Symbol Pos :=
      ⟨{e 0, e 1}, fun o => if o = e 0 then ⟨some (.pos, a), s⟩ else ⟨some (.neg, a), t⟩⟩
    have hip : C.item (e 0) = ⟨some (.pos, a), s⟩ := ite_eq_left rfl
    have hiq : C.item (e 1) = ⟨some (.neg, a), t⟩ := ite_eq_right (Ne.symm h01)
    have hp : e 0 ∈ C.positions := Finset.mem_insert_self _ _
    have hq : e 1 ∈ C.positions := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hitem : ∀ o ∈ C.positions, C.item o = ⟨some (.pos, a), s⟩ ∨
        C.item o = ⟨some (.neg, a), t⟩ := fun o ho => by
      rcases Finset.mem_insert.1 ho with rfl | ho
      · exact Or.inl hip
      · rw [Finset.mem_singleton.1 ho]
        exact Or.inr hiq
    have hC : C.Ranked ar := fun o ho => by
      rcases hitem o ho with h | h <;> rw [h]
      · exact hs
      · exact ht
    have hV : C.vars ⊆ V := fun x hx => by
      obtain ⟨o, ho, hxo⟩ := RankedList.mem_vars.1 hx
      rcases hitem o ho with h | h <;> rw [h] at hxo
      · exact hsV hxo
      · exact htV hxo
    obtain ⟨r, hr, hrC⟩ := exists_injective_notMem C.positions
    obtain ⟨R, -, -, hRu, hRχ, -⟩ := indicator_glue_halfPins (k := k) hE hK hU h3 h4 hH1
      hH2 hC hp hq h01 (s := .pos) (a := a) (congrArg RankedItem.head hip)
      (congrArg RankedItem.head hiq) hV a hr fun x _ => hrC x
    rw [hip, hiq] at hRu hRχ
    exact ⟨R, hRu, hRχ⟩
  · refine ⟨0, fun c hc => absurd hc (by simp), fun η => ?_⟩
    exfalso
    have hground : E.Ground → False := fun g => by
      obtain ⟨⟨u, -, hu⟩, -⟩ := Quotient.exists_rep g
      cases u with
      | var y => simp at hu
      | app b _ => exact hSym ⟨b⟩
    cases s with
    | var x => exact hground (η ⟨x, hsV (by simp)⟩)
    | app b _ => exact hSym ⟨b⟩

/-! ## Theorem 3.42(3): the indicator rule is forced -/

variable (K) in
/-- `K` has the types of ranked lists exactly (Paper II at main c21fa109, Proposition 3.17(2),
ALG-023, at s3-contraction 1079-1083): the types are "the signed symbols `f^s`, with
`f^s ⊥ f^{s̄}`, and one more type, complementary to none, for the plain terms". This is the
setting of Paper II for ranked lists modulo `E`, as Definition 3.41 takes it from Proposition
3.17(2), not an extra hypothesis: `OnRankedLists` asks only that the heads of literals of one
symbol with opposite signs be complementary, and this structure adds the converse. -/
structure OnRankedLists.Exact : Prop extends OnRankedLists K where
  /-- Two types are complementary exactly when they are the heads `a^s` and `a^{s̄}` of literals
  of one symbol with opposite signs. -/
  compl_iff : ∀ τ τ' : Option (Sign × Symbol),
    K.Compl τ τ' ↔ ∃ (s : Sign) (a : Symbol), τ = some (s, a) ∧ τ' = some (s.flip, a)

/-- Two systems with the types of ranked lists exactly have the same pairs. -/
theorem OnRankedLists.Exact.isPair
    {K' : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos)}
    (hK : OnRankedLists.Exact K) (hK' : OnRankedLists.Exact K') {C : RankedConfiguration E Pos}
    {P : Sym2 Pos} (hP : K.IsPair C P) : K'.IsPair C P := by
  obtain ⟨hdiag, hpos, hcompl⟩ := hP
  have hmem : ∀ o ∈ P, o ∈ C.positions := fun o ho => by
    have h := hpos o ho
    rwa [hK.positions_eq] at h
  refine ⟨hdiag, fun o ho => by rw [hK'.positions_eq]; exact hmem o ho,
    fun o ho o' ho' hoo' => ?_⟩
  have h := hcompl o ho o' ho' hoo'
  rw [hK.typ_eq _ _ (hmem o ho), hK.typ_eq _ _ (hmem o' ho'), hK.compl_iff] at h
  rw [hK'.typ_eq _ _ (hmem o ho), hK'.typ_eq _ _ (hmem o' ho'), hK'.compl_iff]
  exact h

/-- **Count-faithfulness from a contraction** (Paper II at main c21fa109, Lemma A.10, ALG-197,
with Theorem 3.42(1), ALG-192): under (A1), (A2) and (A4), over a field of characteristic `0`, if
a linear contraction system on ranked lists modulo `E` with infinitely many positions contracts by
unifiers and satisfies (C3), (C4), (H1) and (H2), then `E` is count-faithful: Theorem 3.42(1)
gives (A3), and Lemma A.10 applies. This is the only use of (A1), (A4) and the characteristic in
the proof of Theorem 3.42(3), as Paper II notes before Theorem 3.46. -/
theorem _root_.Contraction.EquationalTheory.countFaithful_of_contractsByUnifiers [Infinite Pos]
    [CharZero k] (h1 : E.FreshConstants) (hE : E.Regular) (h4E : E.RenamingsOfEquivalent)
    (hK : K.OnRankedLists) (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged)
    (hH1 : K.EliminatesRanked) (hH2 : K.DeletesRanked) : E.CountFaithful k :=
  EquationalTheory.countFaithful h1
    (EquationalTheory.groundMatchingFinite_of_contractsByUnifiers hE hK hU h3 h4 hH1 hH2) h4E k

/-- **The indicator rule is forced, for count-faithful theories** (Paper II at main c21fa109,
Theorem 3.46(1), ALG-204, with Theorem 3.42(3), ALG-192, the direction from a contraction to the
rule): for a count-faithful theory `E` under (A2), over any field, a linear contraction system with
the types of ranked lists modulo `E` exactly and infinitely many positions, that contracts by
unifiers and satisfies (C3), (C4), (H1) and (H2), contracts by every indicator rule.

For a ranked list `M` with a pair `{p, q}`, add half-pins: by Theorem 3.42(2), the coefficients `R`
of the contraction have the count of the indicator function, and so are those of the indicator
rule, by count-faithfulness; deleting the half-pins, by Lemma A.13(1), gives the contraction of
`M`. -/
theorem contractsByRule_of_countFaithful [Infinite Pos] (hc : E.CountFaithful k) (hE : E.Regular)
    (hK : OnRankedLists.Exact K) (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged)
    (hH1 : K.EliminatesRanked) (hH2 : K.DeletesRanked) {I : E.Rule k} (hI : I.IsIndicatorRule) :
    K.ContractsByRule I := by
  classical
  have hK' := hK.toOnRankedLists
  intro M hM p q hP V hV
  obtain ⟨hdiag, hpos, hcompl⟩ := hP
  have hmem : ∀ o ∈ s(p, q), o ∈ M.positions := fun o ho => by
    have h := hpos o ho
    rwa [hK'.positions_eq, positions_mk] at h
  have hp := hmem p (Sym2.mem_mk_left p q)
  have hq := hmem q (Sym2.mem_mk_right p q)
  have hpq : p ≠ q := fun h => hdiag (Sym2.mk_isDiag_iff.2 h)
  obtain ⟨s, a, hsp, hsq⟩ := (hK.compl_iff _ _).1
    (hcompl p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q) hpq)
  rw [hK'.typ_eq _ _ (by rw [positions_mk]; exact hp), typ_mk_of_mem hp] at hsp
  rw [hK'.typ_eq _ _ (by rw [positions_mk]; exact hq), typ_mk_of_mem hq] at hsq
  obtain ⟨r, hr, hrM⟩ := exists_injective_notMem M.positions
  obtain ⟨R, hR, -, -, hχ, -⟩ := indicator_glue_halfPins hE hK' hU h3 h4 hH1 hH2 hM hp hq
    hpq hsp hsq hV a hr fun x _ => hrM x
  -- the coefficients are those of the indicator rule
  have hRI : R = I V (M.item p).arg (M.item q).arg := by
    have hEq : IsEquationOn ar V (M.item p).arg (M.item q).arg :=
      ⟨hM p hp, hM q hq, (RankedList.vars_subset hp).trans hV,
        (RankedList.vars_subset hq).trans hV⟩
    refine sub_eq_zero.1 (hc V _ fun η => ?_)
    rw [map_sub, Pi.sub_apply, hχ η, (hI hEq).2 η, sub_self]
  -- deleting the half-pins
  have hH : (RankedList.halfPins a r V).Ranked ar :=
    RankedList.ranked_literals _ a r V fun _ => trivial
  have hdM : Disjoint M.positions (RankedList.halfPins a r V).positions :=
    Finset.disjoint_left.2 fun o ho ho' => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ho'
      exact hrM x ho
  have hN : K.IsMatching (RankedConfiguration.mk _ (hM.glue_halfPins a r V)) {s(p, q)} :=
    isMatching_singleton _ (hK'.isPair (Finset.mem_union_left _ hp)
      (Finset.mem_union_left _ hq) hpq (by rw [RankedList.item_glue_of_mem hp]; exact hsp)
      (by rw [RankedList.item_glue_of_mem hq]; exact hsq))
  have hdel := contract_sdiff_halfPins hK' hU h3 h4 hH1 (hM.glue_halfPins a r V) hN
    (T := V.image r) (fun o ho => Finset.mem_union_right _ ho)
    (fun P hP o ho ho' => by
      rw [Finset.mem_singleton.1 hP] at ho
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ho'
      rcases Sym2.mem_iff.1 ho with h | h
      · exact hrM x (h ▸ hp)
      · exact hrM x (h ▸ hq))
    (fun o ho => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ho
      exact ⟨a, by rw [RankedList.item_glue_of_not_mem (hrM x), RankedList.item_literals hr]⟩)
  have hMM : (RankedConfiguration.mk ((M.glue (RankedList.halfPins a r V)).sdiff (V.image r))
      ((hM.glue_halfPins a r V).sdiff _) : RankedConfiguration E Pos) =
      RankedConfiguration.mk M hM :=
    mk_eq_mk_of_eqOn (Finset.union_sdiff_cancel_right hdM) fun o ho => by
      have ho' := Finset.mem_sdiff.1 ho
      rcases Finset.mem_union.1 ho'.1 with h | h
      · exact (RankedList.item_glue_of_mem h).symm
      · exact absurd h ho'.2
  rw [hMM, hR, ← Finsupp.mapDomain_comp] at hdel
  rw [hdel, EquationalTheory.Rule.contractPair, ← hRI]
  congr 1
  funext c
  obtain ⟨θ, rfl⟩ := Quot.exists_rep c
  exact inst_glue_sdiff hM hH hdM {p, q} θ

/-- **The indicator rule is forced** (Paper II at main c21fa109, Theorem 3.42(3), ALG-192, the
direction from a contraction to the rule): under (A1), (A2) and (A4), over a field of
characteristic `0`, a linear contraction system with the types of ranked lists modulo `E` exactly
and infinitely many positions, that contracts by unifiers and satisfies (C3), (C4), (H1) and (H2),
contracts by every indicator rule. (A3) is not assumed: Theorem 3.42(1) gives it, and with it
count-faithfulness (`EquationalTheory.countFaithful_of_contractsByUnifiers`), so that
`contractsByRule_of_countFaithful` applies. -/
theorem contractsByRule_of_isIndicatorRule [Infinite Pos] [CharZero k] (h1 : E.FreshConstants)
    (hE : E.Regular) (h4E : E.RenamingsOfEquivalent) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {I : E.Rule k} (hI : I.IsIndicatorRule) : K.ContractsByRule I :=
  contractsByRule_of_countFaithful (EquationalTheory.countFaithful_of_contractsByUnifiers h1 hE h4E
    hK.toOnRankedLists hU h3 h4 hH1 hH2) hE hK hU h3 h4 hH1 hH2 hI

/-- **The contraction is unique, for count-faithful theories** (Paper II at main c21fa109, Theorem
3.46(1), ALG-204, with Theorem 3.42(3), ALG-192): for a count-faithful theory `E` under (A2), over
any field, two linear contraction systems with the types of ranked lists modulo `E` exactly and
infinitely many positions, that contract by unifiers and satisfy (C3), (C4), (H1) and (H2), have
the same contraction along every matching: both contract each pair by the indicator rule, and (C4)
gives the rest. -/
theorem contract_eq_of_countFaithful [Infinite Pos] (hc : E.CountFaithful k) (hE : E.Regular)
    {K' : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos)}
    (hK : OnRankedLists.Exact K) (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged)
    (hH1 : K.EliminatesRanked) (hH2 : K.DeletesRanked) (hK' : OnRankedLists.Exact K')
    (hU' : K'.ContractsByUnifiers) (h3' : K'.Local) (h4' : K'.Staged)
    (hH1' : K'.EliminatesRanked) (hH2' : K'.DeletesRanked) {C : RankedConfiguration E Pos}
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) : K.contract C N = K'.contract C N := by
  classical
  obtain ⟨I, hI⟩ := EquationalTheory.exists_isIndicatorRule
    (EquationalTheory.propertyF_of_contractsByUnifiers (k := k) hE hK.toOnRankedLists hU h3 h4
      hH1 hH2)
  have hR := contractsByRule_of_countFaithful hc hE hK hU h3 h4 hH1 hH2 hI
  have hR' := contractsByRule_of_countFaithful hc hE hK' hU' h3' h4' hH1' hH2' hI
  induction C using RankedConfiguration.ind with
  | h M hM =>
  induction N using Finset.induction_on with
  | empty => rw [h4.1, h4'.1]
  | insert P N₀ hP ih =>
    induction P using Sym2.inductionOn with
    | mk p q =>
    have hNeq : insert s(p, q) N₀ = N₀ ∪ {s(p, q)} := by
      rw [Finset.insert_eq, Finset.union_comm]
    rw [hNeq] at hN ⊢
    have hN₀ : K.IsMatching (RankedConfiguration.mk M hM) N₀ :=
      hN.subset Finset.subset_union_left
    have hN' : K'.IsMatching (RankedConfiguration.mk M hM) (N₀ ∪ {s(p, q)}) :=
      ⟨fun P hP => hK.isPair hK' (hN.1 P hP), hN.2⟩
    rw [h4.2 (Finset.disjoint_singleton_right.2 hP) hN,
      h4'.2 (Finset.disjoint_singleton_right.2 hP) hN', ← ih hN₀]
    refine Finsupp.sum_congr fun D hD => ?_
    obtain ⟨θ, -, rfl⟩ := exists_inst_of_mem_support hK.toOnRankedLists hU h4 hM hN₀ hD
    have hpair : K.IsPair (inst (M.sdiff (pairSupport N₀)) (hM.sdiff _) θ) s(p, q) :=
      hK.toOnRankedLists.isPair_inst
        (hN.1 _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        (notMem_pairSupport_of_isMatching hP hN) θ
    have hL := (hM.sdiff (pairSupport N₀)).subst θ.respectsArity
    congr 1
    exact (hR hL hpair (Finset.Subset.refl _)).trans
      (hR' hL (hK.isPair hK' hpair) (Finset.Subset.refl _)).symm

/-- **The contraction is unique** (Paper II at main c21fa109, Theorem 3.42(3), ALG-192): under
(A1), (A2) and (A4), over a field of characteristic `0`, two linear contraction systems with the
types of ranked lists modulo `E` exactly and infinitely many positions, that contract by unifiers
and satisfy (C3), (C4), (H1) and (H2), have the same contraction along every matching
(`contract_eq_of_countFaithful`, by `EquationalTheory.countFaithful_of_contractsByUnifiers`). -/
theorem contract_eq_of_contractsByUnifiers [Infinite Pos] [CharZero k] (h1 : E.FreshConstants)
    (hE : E.Regular) (h4E : E.RenamingsOfEquivalent)
    {K' : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos)}
    (hK : OnRankedLists.Exact K) (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged)
    (hH1 : K.EliminatesRanked) (hH2 : K.DeletesRanked) (hK' : OnRankedLists.Exact K')
    (hU' : K'.ContractsByUnifiers) (h3' : K'.Local) (h4' : K'.Staged)
    (hH1' : K'.EliminatesRanked) (hH2' : K'.DeletesRanked) {C : RankedConfiguration E Pos}
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) : K.contract C N = K'.contract C N :=
  contract_eq_of_countFaithful (EquationalTheory.countFaithful_of_contractsByUnifiers h1 hE h4E
    hK.toOnRankedLists hU h3 h4 hH1 hH2) hE hK hU h3 h4 hH1 hH2 hK' hU' h3' h4' hH1' hH2' hN

end LinearContractionSystem

end Contraction
