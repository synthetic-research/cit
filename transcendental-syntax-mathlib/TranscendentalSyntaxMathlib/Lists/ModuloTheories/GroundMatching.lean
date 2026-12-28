import TranscendentalSyntaxMathlib.Lists.ModuloTheories.PinIdentity

/-!
# Contraction along ground pairs

Paper II (Algebra) at main c21fa109, Theorem 3.42(1) (*The indicator rule*, ALG-192), under (A2),
for a linear contraction system on ranked lists modulo `E` (`LinearContractionSystem.OnRankedLists`)
with infinitely many positions that contracts by unifiers and satisfies (C3), (C4), (H1) and (H2).

* `contract_of_groundMatchingPairs`: Theorem 3.42(1). A ranked list `M` with a matching `N` of
  pairs of literals `e^s(t)` and `e^{s̄}(g)` with ground arguments `g` (`GroundMatchingPairs`),
  whose variables all occur in arguments of the pairs, contracts along `N` to `Σ_ρ [Lρ]`, for the
  list `L` of its other positions, over the ground substitutions `ρ` of its variables, with values
  modulo `E`, that unify the pairs (`EquationalTheory.SolPairs`); they are finitely many, a finite
  set `S`.
* `EquationalTheory.groundMatchingFinite_of_contractsByUnifiers`: so `E` satisfies (A3).
* `contract_mul_pins_of_ground`: pins against half-pins with ground arguments, by Lemma A.12 at
  each pair; `mul_inst_pins` and `positions_sdiff_pinPairs`: the product of `[Yθ]` and the pins,
  and its positions outside their pairs.
* `inst_eq_inst_iff`: the arguments `x` at given positions, such as those of half-pins, record a
  ground substitution, up to `=_E`.

The proof adds the half-pins `f^+(x)` for all the variables at once, compares the two sides of the
pin identity (`PinIdentity.lean`) at each ground substitution, both given by Lemma A.12, and
deletes the half-pins by Lemma A.13(1). Paper II's proof of (1) goes instead by induction on the
number of variables, one half-pin at a time, through Lemma A.13(2), and uses characteristic `0` to
rule out the solutions that the half-pin does not show; this proof uses neither. Readings: Paper
II takes pairs `[e_i^+(t_i), e_i^-(g_i)]` and a list `L` whose variables occur in `t_1, …, t_n`;
here a pair may take either sign first, and the condition on `L` reads: every variable of the list
occurs in an argument of a literal of the pairs. Positions replace new symbols, as in
`PinIdentity.lean`, and the weights lie in any field.

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `pos`, `neg` and `flip`; from
`Sources/RankedTerms.lean`, `RankedTerm` with `var`, `app`, `subst` with `subst_var`, and
`RespectsArity`. From this package: from `ContractionSystems/ContractionSystem.lean`,
`LinearContractionSystem` with `mul`, `contract`, `IsMatching`, `Local` and `Staged`, and
`pairSupport` with `mem_pairSupport`; from `EquationalTheories/Terms.lean`, `vars` with `vars_var`
and `mem_vars_subst`; from `EquationalTheories/Theories.lean`, `EquationalTheory` with `Regular`
and `eqv_subst_of_vars`, and `Eqv` with `Eqv.refl`, `Eqv.symm` and `Eqv.vars_eq`; from
`EquationalTheories/Substitutions.lean`, `RankedSubst` with `respectsArity`, and, in
`EquationalTheory`, `Ground` with `groundMk`, `rep` with `vars_rep`, `vars_subst_rep`,
`eqv_rep_iff` and `eqv_rep_rep_iff`, and `GroundMatchingFinite`; from `RankedLists.lean`,
`RankedItem` with `head` and `arg`, and `RankedList` with `positions`, `item`, `vars` with
`mem_vars`, `vars_subset`, `vars_glue_subset` and `vars_sdiff_subset`, `subst` with
`positions_subst` and `arg_subst`, `sdiff` with `positions_sdiff`, `glue` with `positions_glue`,
`item_glue_of_mem` and `item_glue_of_not_mem`, `Apart`, and `Ranked` with `Ranked.subst`,
`Ranked.sdiff` and `Ranked.glue`; from `Configurations.lean`, `RankedConfiguration` with `mk`,
`mk_eq_mk`, `mk_eq_mk_of_eqv`, `mk_eq_mk_of_eqOn`, `mk_mul_mk_of_apart` and `positions_mk`, and
`inst` with `positions_inst`; from `Unifiers.lean`, `EquationalTheory.UnifiesPairs`, and, in
`LinearContractionSystem`, `OnRankedLists` with `OnRankedLists.positions_eq` and
`OnRankedLists.mul_eq`, `ContractsByUnifiers`, `EliminatesRanked`, `DeletesRanked` and
`exists_inst_of_mem_support`; from `Pins.lean`, `subst_of_vars_eq_empty`; from `PinIdentity.lean`,
`exists_injective_notMem`, `exists_pinPlaces`, `PinPlaces.injective_right`,
`PinPlaces.left_ne_right` and `PinPlaces.right_notMem`, `RankedList.literals` with
`item_literals`, `positions_literals` and `ranked_literals`, `RankedList.halfPins` with
`vars_halfPins`, `RankedList.pins` with `vars_pins`, `pinPairs`, and, in
`LinearContractionSystem`, `OnRankedLists.isMatching_glue`, `OnRankedLists.isMatching_inst`,
`OnRankedLists.isMatching_pinPairs`, `contract_sdiff_halfPins`, `GroundPairs`,
`contract_of_groundPairs` and `contract_inst_eq_sum`.

From Mathlib, the main notions only: `Infinite.natEmbedding`, `Set.Finite.preimage`,
`Finite.of_injective`, `Finsupp.mapDomain_finsetSum` and `Finsupp.sum_ite_eq'`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {ar : Symbol → ℕ}
  {E : EquationalTheory Symbol ar} {Pos : Type v}

/-- The pairs of `N` are pairs of literals `a^s(t)` and `a^{s̄}(g)` of one symbol with opposite
signs, the second with a ground argument: the pairs `[e_i^+(t_i), e_i^-(g_i)]` of Theorem 3.42(1),
with either sign first. In `GroundPairs` both arguments are ground. -/
def GroundMatchingPairs (M : RankedList Symbol Pos) (N : Finset (Sym2 Pos)) : Prop :=
  ∀ P ∈ N, ∃ (p q : Pos) (s : Sign) (a : Symbol), P = s(p, q) ∧
    (M.item p).head = some (s, a) ∧ (M.item q).head = some (s.flip, a) ∧
      RankedTerm.vars (M.item q).arg = ∅

namespace EquationalTheory

variable (E) in
/-- The ground substitutions `ρ` of the variables of `V`, with values modulo `E`, that unify the
equations of the pairs of `N` on `M`. -/
def SolPairs (V : Finset ℕ) (M : RankedList Symbol Pos) (N : Finset (Sym2 Pos)) :
    Set (V → E.Ground) :=
  {ρ | E.UnifiesPairs M N (E.rep ρ)}

end EquationalTheory

/-! ## Instances -/

/-- Substitutions with values equal modulo `E` at the variables of a list give the same
configuration. -/
theorem inst_eq_inst_of_eqv {L : RankedList Symbol Pos} (hL : L.Ranked ar)
    {θ θ' : RankedSubst ar} (h : ∀ x ∈ L.vars, E.Eqv (θ x) (θ' x)) :
    (inst L hL θ : RankedConfiguration E Pos) = inst L hL θ' :=
  mk_eq_mk_of_eqv rfl fun _ ho => ⟨rfl, EquationalTheory.eqv_subst_of_vars _ fun z hz =>
    (h z (RankedList.vars_subset (L := L) ho hz)).symm⟩

/-- **Arguments record a substitution.** For a ranked list `Y` with its variables in `V` and, for
each `x ∈ V`, a position `r x` with the argument `x`, whatever its head, such as the half-pin
`f^+(x)`, and a substitution `θ` ground on `V`, `[Yθ] = [Yθ']` exactly when `xθ' =_E xθ` for every
`x ∈ V`. -/
theorem inst_eq_inst_iff {Y : RankedList Symbol Pos} (hY : Y.Ranked ar) {V : Finset ℕ}
    (hYV : Y.vars ⊆ V) {r : ℕ → Pos}
    (hplace : ∀ x ∈ V, r x ∈ Y.positions ∧ (Y.item (r x)).arg = .var x)
    {θ θ' : RankedSubst ar} (hθ : ∀ x ∈ V, RankedTerm.vars (θ x) = ∅) :
    (inst Y hY θ : RankedConfiguration E Pos) = inst Y hY θ' ↔
      ∀ x ∈ V, E.Eqv (θ' x) (θ x) := by
  refine ⟨fun h x hx => ?_, fun h => inst_eq_inst_of_eqv hY fun x hx => (h x (hYV hx)).symm⟩
  obtain ⟨-, σ, hσ⟩ := mk_eq_mk.1 h
  have h' := (hσ (r x) (hplace x hx).1).2
  rw [RankedList.arg_subst, RankedList.arg_subst, (hplace x hx).2, subst_var, subst_var,
    subst_of_vars_eq_empty (hθ x hx)] at h'
  exact h'

variable [DecidableEq Pos]

/-- A list with a list `L'` after it, outside a set `S` and then outside the positions of `L'`, is
the list outside `S`, when the positions of `L'` are new. -/
theorem inst_glue_sdiff {L L' : RankedList Symbol Pos} (hL : L.Ranked ar) (hL' : L'.Ranked ar)
    (hd : Disjoint L.positions L'.positions) (S : Finset Pos) (θ : RankedSubst ar) :
    (inst (((L.glue L').sdiff S).sdiff L'.positions) (((hL.glue hL').sdiff S).sdiff _) θ :
      RankedConfiguration E Pos) = inst (L.sdiff S) (hL.sdiff S) θ := by
  have hpos : ∀ o, o ∈ (((L.glue L').sdiff S).sdiff L'.positions).positions ↔
      o ∈ (L.sdiff S).positions := fun o => by
    simp only [RankedList.positions_sdiff, RankedList.positions_glue, Finset.mem_sdiff,
      Finset.mem_union]
    constructor
    · rintro ⟨⟨h₁ | h₁, h₂⟩, h₃⟩
      · exact ⟨h₁, h₂⟩
      · exact absurd h₁ h₃
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨Or.inl h₁, h₂⟩, Finset.disjoint_left.1 hd h₁⟩
  refine mk_eq_mk_of_eqOn (Finset.ext hpos) fun o ho => ?_
  have hoL : o ∈ L.positions := (Finset.mem_sdiff.1 ((hpos o).1 ho)).1
  show (⟨(L.item o).head, subst θ (L.item o).arg⟩ : RankedItem Symbol) =
    ⟨((L.glue L').item o).head, subst θ ((L.glue L').item o).arg⟩
  rw [RankedList.item_glue_of_mem hoL]

/-- The positions of the pairs of pins and half-pins. -/
theorem pairSupport_pinPairs (r r' : ℕ → Pos) (V : Finset ℕ) :
    pairSupport (pinPairs r r' V) = V.image r ∪ V.image r' := by
  ext o
  simp only [mem_pairSupport, pinPairs, Finset.mem_image, Finset.mem_union]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, ho⟩
    rcases Sym2.mem_iff.1 ho with rfl | rfl
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨_, ⟨x, hx, rfl⟩, Sym2.mem_mk_right _ _⟩
    · exact ⟨_, ⟨x, hx, rfl⟩, Sym2.mem_mk_left _ _⟩

/-- Outside the pairs of pins and half-pins, the list `Yθ` followed by pins at places `r' x`
outside `Y` has the positions of `Y` outside the half-pins at `r x`. -/
theorem positions_sdiff_pinPairs {Y : RankedList Symbol Pos} {V : Finset ℕ} {f : Symbol}
    {r r' : ℕ → Pos} (hr'Y : ∀ x ∈ V, r' x ∉ Y.positions) (θ g : ℕ → RankedTerm Symbol) :
    (((Y.subst θ).glue (RankedList.pins f r' V g)).sdiff
      (pairSupport (pinPairs r r' V))).positions = (Y.sdiff (V.image r)).positions := by
  ext o
  simp only [pairSupport_pinPairs, RankedList.positions_sdiff, RankedList.positions_glue,
    RankedList.positions_subst, RankedList.positions_literals, Finset.mem_sdiff,
    Finset.mem_union]
  constructor
  · rintro ⟨h₁ | h₁, h₂⟩
    · exact ⟨h₁, fun h => h₂ (Or.inl h)⟩
    · exact absurd (Or.inr h₁) h₂
  · rintro ⟨h₁, h₂⟩
    refine ⟨Or.inl h₁, ?_⟩
    rintro (h | h)
    · exact h₂ h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact hr'Y y hy h₁

namespace LinearContractionSystem

variable
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos)}

/-! ## Pins against ground half-pins -/

/-- The product of `[Yθ]` and the pins `f^-(xη)` at places `r' x` outside `Y` is the configuration
of the list `Yθ` followed by the pins. -/
theorem mul_inst_pins (hK : K.OnRankedLists) {Y : RankedList Symbol Pos} (hY : Y.Ranked ar)
    {V : Finset ℕ} {f : Symbol} {r' : ℕ → Pos} (hr' : Function.Injective r')
    (hr'Y : ∀ x ∈ V, r' x ∉ Y.positions) (θ : RankedSubst ar) (η : V → E.Ground) :
    K.mul (inst Y hY θ) (RankedConfiguration.mk (RankedList.pins f r' V (E.rep η))
        (RankedList.ranked_literals _ f r' V (E.rep η).respectsArity)) =
      RankedConfiguration.mk ((Y.subst θ).glue (RankedList.pins f r' V (E.rep η)))
        ((hY.subst θ.respectsArity).glue
          (RankedList.ranked_literals _ f r' V (E.rep η).respectsArity)) := by
  have hPvars : (RankedList.pins f r' V (E.rep η)).vars = ∅ :=
    RankedList.vars_pins hr' f V fun x hx => EquationalTheory.vars_rep η hx
  rw [hK.mul_eq _ _ (by
    rw [positions_inst, positions_mk]
    refine Finset.disjoint_left.2 fun o ho ho' => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho'
    exact hr'Y y hy ho)]
  exact mk_mul_mk_of_apart (by
    rw [RankedList.Apart, hPvars]
    exact Finset.disjoint_empty_right _)

open Classical in
/-- **Pins against ground half-pins** (Paper II at main c21fa109, the proof of Theorem 3.42(1),
ALG-192): for a ranked list `Y` with the half-pins `f^+(x)` at `r x`, for `x ∈ V`, and a
substitution `θ` ground on `V`, the product of `[Yθ]` and the pins `f^-(xη)` at `r' x` contracts
along their pairs to `[Y'θ]`, for the list `Y'` of the positions of `Y` outside the half-pins, if
`xθ =_E xη` for every `x ∈ V`, and to `0` otherwise: Lemma A.12, once for each pair. -/
theorem contract_mul_pins_of_ground [Infinite Pos] (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {Y : RankedList Symbol Pos} (hY : Y.Ranked ar) {V : Finset ℕ}
    {f : Symbol} {r r' : ℕ → Pos} (hr : Function.Injective r) (hr' : Function.Injective r')
    (hrr' : ∀ x ∈ V, ∀ y ∈ V, r x ≠ r' y)
    (hhalf : ∀ x ∈ V, r x ∈ Y.positions ∧ Y.item (r x) = ⟨some (.pos, f), .var x⟩)
    (hr'Y : ∀ x ∈ V, r' x ∉ Y.positions) {θ : RankedSubst ar}
    (hθ : ∀ x ∈ V, RankedTerm.vars (θ x) = ∅) (η : V → E.Ground) :
    K.contract (K.mul (inst Y hY θ) (RankedConfiguration.mk (RankedList.pins f r' V (E.rep η))
        (RankedList.ranked_literals _ f r' V (E.rep η).respectsArity))) (pinPairs r r' V) =
      if ∀ x ∈ V, E.Eqv (θ x) (E.rep η x) then
        Finsupp.single (inst (Y.sdiff (V.image r)) (hY.sdiff _) θ) 1
      else 0 := by
  classical
  have hX := mul_inst_pins (f := f) hK hY hr' hr'Y θ η
  set P := RankedList.pins f r' V (E.rep η) with hPdef
  have hP : P.Ranked ar := RankedList.ranked_literals _ f r' V (E.rep η).respectsArity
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
  have hQ : K.IsMatching (RankedConfiguration.mk Z hZ) (pinPairs r r' V) :=
    hK.isMatching_pinPairs hr hr' hrr' (fun x hx => ⟨(hZhalf x hx).1, by rw [(hZhalf x hx).2]⟩)
      fun x hx => ⟨(hZpin x hx).1, by rw [(hZpin x hx).2]⟩
  have hg : GroundPairs Z (pinPairs r r' V) := by
    intro Q hQ'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ'
    refine ⟨r' x, r x, .neg, f, rfl, by rw [(hZpin x hx).2], by rw [(hZhalf x hx).2]; rfl, ?_, ?_⟩
    · rw [(hZpin x hx).2]
      exact EquationalTheory.vars_rep η hx
    · rw [(hZhalf x hx).2]
      exact hθ x hx
  rw [hX, contract_of_groundPairs hK hU h4 hH1 hH2 hZ hQ hg]
  have hcond : (∀ Q ∈ pinPairs r r' V, ∀ p ∈ Q, ∀ q ∈ Q, E.Eqv (Z.item p).arg (Z.item q).arg) ↔
      ∀ x ∈ V, E.Eqv (θ x) (E.rep η x) := by
    constructor
    · intro h x hx
      have h' := h _ (Finset.mem_image_of_mem _ hx) (r x) (Sym2.mem_mk_right _ _) (r' x)
        (Sym2.mem_mk_left _ _)
      rwa [(hZhalf x hx).2, (hZpin x hx).2] at h'
    · intro h Q hQ' p hp q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ'
      have h₁ := (hZhalf x hx).2
      have h₂ := (hZpin x hx).2
      rcases Sym2.mem_iff.1 hp with rfl | rfl <;> rcases Sym2.mem_iff.1 hq with rfl | rfl
      · exact EquationalTheory.Eqv.refl _
      · rw [h₁, h₂]
        exact (h x hx).symm
      · rw [h₁, h₂]
        exact h x hx
      · exact EquationalTheory.Eqv.refl _
  have hrest : (RankedConfiguration.mk (Z.sdiff (pairSupport (pinPairs r r' V))) (hZ.sdiff _) :
      RankedConfiguration E Pos) = inst (Y.sdiff (V.image r)) (hY.sdiff _) θ := by
    have hpos : (Z.sdiff (pairSupport (pinPairs r r' V))).positions =
        (Y.sdiff (V.image r)).positions := positions_sdiff_pinPairs hr'Y θ (E.rep η)
    refine mk_eq_mk_of_eqOn hpos fun o ho => ?_
    have hoY : o ∈ Y.positions := by
      rw [hpos] at ho
      exact (Finset.mem_sdiff.1 ho).1
    show (⟨(Y.item o).head, subst θ (Y.item o).arg⟩ : RankedItem Symbol) = Z.item o
    rw [hZdef, RankedList.item_glue_of_mem (L := Y.subst θ) hoY]
    rfl
  by_cases hc : ∀ x ∈ V, E.Eqv (θ x) (E.rep η x)
  · rw [ite_eq_left (hcond.2 hc), ite_eq_left hc, hrest]
  · rw [ite_eq_right fun h => hc (hcond.1 h), ite_eq_right hc]

/-! ## Theorem 3.42(1) -/

/-- **Contraction along ground pairs** (Paper II at main c21fa109, Theorem 3.42(1), ALG-192):
under (A2), for a linear contraction system on ranked lists modulo `E` with infinitely many
positions that contracts by unifiers and satisfies (C3), (C4), (H1) and (H2), take a ranked list
`M` with a matching `N` of pairs `[e^s(t), e^{s̄}(g)]` of literals, with ground arguments `g`, such
that every variable of `M` occurs in an argument of a literal of the pairs. Then the configuration
of `M` contracts along `N` to `Σ_ρ [Lρ]`, for the list `L` of its other positions, over the ground
substitutions `ρ` of the variables of `M`, with values modulo `E`, that unify the equations of the
pairs; and these are finitely many, the finite set `S`.

Add the half-pins `f^+(x)` at new positions `r x`, for the variables `x` of `M`; by Lemma A.13(1)
deleting them afterwards gives the contraction of `M`. Each configuration of the contraction of the
list `M⁺` with the half-pins is `[L⁺θ]`, for the list `L⁺` of its positions outside `N` and a
unifier `θ` ground on the variables, by (A2). Its coefficient at `[L⁺η]`, for a ground `η`, is `1`
if `η` unifies the pairs and `0` otherwise: by the pin identity, `[Mη]/N` is the sum of the
coefficients of `M⁺/N` times the contractions of the pins, and both sides are given by Lemma A.12.
The half-pins record `η`, so the configurations `[L⁺η]` are distinct, and the coefficients count
the unifiers. -/
theorem contract_of_groundMatchingPairs [Infinite Pos] (hE : E.Regular) (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching (RankedConfiguration.mk M hM) N)
    (hg : GroundMatchingPairs M N)
    (hvars : ∀ x ∈ M.vars, ∃ P ∈ N, ∃ o ∈ P, x ∈ RankedTerm.vars (M.item o).arg)
    {V : Finset ℕ} (hV : M.vars = V) :
    ∃ S : Finset (V → E.Ground), (S : Set (V → E.Ground)) = E.SolPairs V M N ∧
      K.contract (RankedConfiguration.mk M hM) N =
        ∑ ρ ∈ S, Finsupp.single (inst (M.sdiff (pairSupport N)) (hM.sdiff _) (E.rep ρ)) 1 := by
  classical
  subst hV
  have hNM : ∀ P ∈ N, ∀ o ∈ P, o ∈ M.positions := fun P hP o ho => by
    have h := (hN.1 P hP).2.1 o ho
    rwa [hK.positions_eq, positions_mk] at h
  rcases N.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · -- no pairs, and so no variables
    have hV : ∀ x, x ∉ M.vars := fun x hx => by
      obtain ⟨P, hP, -⟩ := hvars x hx
      exact Finset.notMem_empty P hP
    have hρ : ∀ ρ ρ' : M.vars → E.Ground, ρ = ρ' := fun ρ ρ' => funext fun x =>
      absurd x.2 (hV x.1)
    let ρ₀ : M.vars → E.Ground := fun x => absurd x.2 (hV x.1)
    refine ⟨{ρ₀}, ?_, ?_⟩
    · ext ρ
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      exact ⟨fun _ P hP => absurd hP (Finset.notMem_empty P), fun _ => hρ ρ ρ₀⟩
    · rw [h4.1, Finset.sum_singleton]
      congr 1
      refine mk_eq_mk_of_eqOn (by simp [pairSupport]) fun o ho => ?_
      show (⟨(M.item o).head, subst (E.rep ρ₀) (M.item o).arg⟩ : RankedItem Symbol) = M.item o
      rw [subst_of_vars_eq_empty (Finset.eq_empty_of_forall_notMem fun z hz =>
        hV z (RankedList.vars_subset ho hz))]
  -- a symbol for the half-pins, from a pair
  obtain ⟨-, -, -, f, -, -, -, -⟩ := hg P₀ hP₀
  obtain ⟨r, hr, hrM⟩ := exists_injective_notMem M.positions
  have hdM : Disjoint M.positions (M.vars.image r) := Finset.disjoint_left.2 fun o ho ho' => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ho'
    exact hrM x ho
  have hH : (RankedList.halfPins f r M.vars).Ranked ar :=
    RankedList.ranked_literals _ f r M.vars fun _ => trivial
  have hM' : (M.glue (RankedList.halfPins f r M.vars)).Ranked ar := hM.glue hH
  have hN' : K.IsMatching (RankedConfiguration.mk _ hM') N := hK.isMatching_glue hN hH
  have hNM' : ∀ P ∈ N, ∀ o ∈ P, (M.glue (RankedList.halfPins f r M.vars)).item o = M.item o :=
    fun P hP o ho => RankedList.item_glue_of_mem (hNM P hP o ho)
  have hrN : ∀ x, r x ∉ pairSupport N := fun x h => by
    obtain ⟨P, hP, ho⟩ := mem_pairSupport.1 h
    exact hrM x (hNM P hP _ ho)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, K.contract (RankedConfiguration.mk _ hM') N = Φ := ⟨_, rfl⟩
  set Y := (M.glue (RankedList.halfPins f r M.vars)).sdiff (pairSupport N) with hYdef
  have hY : Y.Ranked ar := hM'.sdiff _
  have hYhalf : ∀ x ∈ M.vars, r x ∈ Y.positions ∧ Y.item (r x) = ⟨some (.pos, f), .var x⟩ :=
    fun x hx => ⟨Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem r hx),
      hrN x⟩, by
        show (M.glue (RankedList.halfPins f r M.vars)).item (r x) = _
        rw [RankedList.item_glue_of_not_mem (hrM x), RankedList.item_literals hr]⟩
  have hYarg : ∀ x ∈ M.vars, r x ∈ Y.positions ∧ (Y.item (r x)).arg = .var x :=
    fun x hx => ⟨(hYhalf x hx).1, by rw [(hYhalf x hx).2]⟩
  have hYV : Y.vars ⊆ M.vars := fun x hx => by
    have h := RankedList.vars_glue_subset M _ (RankedList.vars_sdiff_subset _ _ hx)
    rw [RankedList.vars_halfPins hr] at h
    exact (Finset.mem_union.1 h).elim id id
  have hL : (M.sdiff (pairSupport N)).Ranked ar := hM.sdiff _
  -- the configurations of `M⁺/N`
  have hsupp : ∀ D ∈ Φ.support, ∃ θ : RankedSubst ar,
      (∀ x ∈ M.vars, RankedTerm.vars (θ x) = ∅) ∧ D = inst Y hY θ := by
    intro D hD
    rw [← hΦ] at hD
    obtain ⟨θ, hθ, rfl⟩ := exists_inst_of_mem_support hK hU h4 hM' hN' hD
    refine ⟨θ, fun x hx => ?_, rfl⟩
    obtain ⟨P, hP, o, ho, hxo⟩ := hvars x hx
    obtain ⟨p, q, s, a, rfl, -, -, hgq⟩ := hg P hP
    have hpq := hθ _ hP p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q)
    rw [hNM' _ hP p (Sym2.mem_mk_left p q), hNM' _ hP q (Sym2.mem_mk_right p q),
      subst_of_vars_eq_empty hgq] at hpq
    have hvp := (hpq.vars_eq hE).trans hgq
    rcases Sym2.mem_iff.1 ho with h | h
    · subst h
      exact Finset.eq_empty_of_forall_notMem fun z hz => Finset.notMem_empty z
        (hvp ▸ RankedTerm.mem_vars_subst.2 ⟨x, hxo, hz⟩)
    · subst h
      rw [hgq] at hxo
      exact absurd hxo (Finset.notMem_empty x)
  -- the coefficients of `M⁺/N`
  have hcoef : ∀ η : M.vars → E.Ground,
      Φ (inst Y hY (E.rep η)) = if η ∈ E.SolPairs M.vars M N then 1 else 0 := by
    intro η
    obtain ⟨r', hrr⟩ := exists_pinPlaces M.positions M.vars hr fun x _ => hrM x
    set E₀ : RankedConfiguration E Pos := inst (M.sdiff (pairSupport N)) hL (E.rep η) with hE₀
    set Pc : RankedConfiguration E Pos := RankedConfiguration.mk
      (RankedList.pins f r' M.vars (E.rep η))
      (RankedList.ranked_literals _ f r' M.vars (E.rep η).respectsArity) with hPc
    have hid : K.contract (inst M hM (E.rep η)) N =
        Φ.sum fun D a => a • K.contract (K.mul D Pc) (pinPairs r r' M.vars) := by
      rw [← hΦ]
      exact contract_inst_eq_sum hK h3 h4 hH1 hM hN f hrr η
    -- the left side, by Lemma A.12 at the pairs of `N`
    have hlhs : K.contract (inst M hM (E.rep η)) N =
        if η ∈ E.SolPairs M.vars M N then Finsupp.single E₀ 1 else 0 := by
      have hZg : GroundPairs (M.subst (E.rep η)) N := fun P hP => by
        obtain ⟨p, q, s, a, rfl, hip, hiq, hgq⟩ := hg P hP
        refine ⟨p, q, s, a, rfl, hip, hiq, ?_, ?_⟩
        · exact EquationalTheory.vars_subst_rep η
            (RankedList.vars_subset (hNM _ hP p (Sym2.mem_mk_left p q)))
        · show RankedTerm.vars (subst (E.rep η) (M.item q).arg) = ∅
          rw [subst_of_vars_eq_empty hgq]
          exact hgq
      refine (contract_of_groundPairs hK hU h4 hH1 hH2 (hM.subst (E.rep η).respectsArity)
        (hK.isMatching_inst hN (E.rep η)) hZg).trans ?_
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    -- the right side, by the pins
    have hr'Y : ∀ x ∈ M.vars, r' x ∉ Y.positions := fun x hx h => by
      rcases Finset.mem_union.1 (Finset.mem_sdiff.1 h).1 with h' | h'
      · exact hrr.right_notMem x hx h'
      · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h'
        exact hrr.left_ne_right y hy x hx hyx
    have hrhs : ∀ D ∈ Φ.support, K.contract (K.mul D Pc) (pinPairs r r' M.vars) =
        if D = inst Y hY (E.rep η) then Finsupp.single E₀ 1 else 0 := by
      intro D hD
      obtain ⟨θ, hθ, rfl⟩ := hsupp D hD
      rw [hPc, contract_mul_pins_of_ground hK hU h4 hH1 hH2 hY hr hrr.injective_right
        hrr.left_ne_right hYhalf hr'Y hθ η]
      have hiff := inst_eq_inst_iff (E := E) hY hYV hYarg (θ := θ) (θ' := E.rep η) hθ
      by_cases hc : ∀ x ∈ M.vars, E.Eqv (θ x) (E.rep η x)
      · rw [ite_eq_left hc, ite_eq_left (hiff.2 fun x hx => (hc x hx).symm)]
        congr 1
        exact (inst_glue_sdiff hM hH hdM (pairSupport N) θ).trans
          (inst_eq_inst_of_eqv hL fun x hx => hc x (RankedList.vars_sdiff_subset _ _ hx))
      · rw [ite_eq_right hc, ite_eq_right fun h => hc fun x hx => ((hiff.1 h) x hx).symm]
    have hsum : (Φ.sum fun D a => a • K.contract (K.mul D Pc) (pinPairs r r' M.vars)) =
        Φ.sum fun D a => if D = inst Y hY (E.rep η) then a • Finsupp.single E₀ (1 : k) else 0 :=
      Finsupp.sum_congr fun D hD => by simp only [hrhs D hD, smul_ite_zero]
    rw [hlhs, hsum, Finsupp.sum_ite_eq'] at hid
    have hval : Finsupp.single E₀ (Φ (inst Y hY (E.rep η))) =
        if η ∈ E.SolPairs M.vars M N then Finsupp.single E₀ 1 else 0 := by
      rw [← Finsupp.smul_single_one, hid]
      split_ifs with h
      · rfl
      · rw [Finsupp.notMem_support_iff.1 h, zero_smul]
    split_ifs at hval ⊢ with h
    · exact Finsupp.single_injective E₀ hval
    · exact Finsupp.single_eq_zero.1 hval
  -- the configurations `[L⁺ρ]` are distinct, and they make up `M⁺/N`
  have hinj : Function.Injective fun ρ : M.vars → E.Ground =>
      (inst Y hY (E.rep ρ) : RankedConfiguration E Pos) := by
    intro ρ ρ' h
    have h' := (inst_eq_inst_iff hY hYV hYarg fun x hx => EquationalTheory.vars_rep ρ hx).1 h
    funext x
    exact ((EquationalTheory.eqv_rep_rep_iff ρ' ρ x.2 x.2).1 (h' x x.2)).symm
  have hsuppρ : ∀ D ∈ Φ.support, ∃ ρ : M.vars → E.Ground, D = inst Y hY (E.rep ρ) := by
    intro D hD
    obtain ⟨θ, hθ, rfl⟩ := hsupp D hD
    refine ⟨fun x => E.groundMk (θ x) (θ.respectsArity x) (hθ x x.2),
      inst_eq_inst_of_eqv hY fun x hx => ?_⟩
    exact ((EquationalTheory.eqv_rep_iff _ (hYV hx) (θ.respectsArity x)
      (hθ x (hYV hx))).2 rfl).symm
  have hSol : E.SolPairs M.vars M N ⊆
      (fun ρ => (inst Y hY (E.rep ρ) : RankedConfiguration E Pos)) ⁻¹' ↑Φ.support :=
    fun ρ hρ => by
      show inst Y hY (E.rep ρ) ∈ (Φ.support : Set (RankedConfiguration E Pos))
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hcoef ρ, ite_eq_left hρ]
      exact one_ne_zero
  have hfin : (E.SolPairs M.vars M N).Finite :=
    (Φ.support.finite_toSet.preimage hinj.injOn).subset hSol
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  have hΦS : Φ = ∑ ρ ∈ hfin.toFinset, Finsupp.single (inst Y hY (E.rep ρ)) (1 : k) := by
    ext D
    rw [_root_.sum_apply]
    by_cases hD : D ∈ Φ.support
    · obtain ⟨ρ, rfl⟩ := hsuppρ D hD
      have hρ : ρ ∈ E.SolPairs M.vars M N := by
        by_contra h
        exact Finsupp.mem_support_iff.1 hD (by rw [hcoef ρ, ite_eq_right h])
      rw [hcoef ρ, ite_eq_left hρ, Finset.sum_eq_single ρ
        (fun ρ' _ hne => Finsupp.single_eq_of_ne' (hinj.ne hne))
        (fun h => absurd (hfin.mem_toFinset.2 hρ) h), Finsupp.single_eq_same]
    · rw [Finsupp.notMem_support_iff.1 hD]
      refine (Finset.sum_eq_zero fun ρ hρ => Finsupp.single_eq_of_ne' fun h => hD ?_).symm
      rw [← h, Finsupp.mem_support_iff, hcoef ρ, ite_eq_left (hfin.mem_toFinset.1 hρ)]
      exact one_ne_zero
  -- deleting the half-pins, by Lemma A.13(1)
  have hT : M.vars.image r ⊆ (M.glue (RankedList.halfPins f r M.vars)).positions :=
    fun o ho => Finset.mem_union_right _ ho
  have hTN : ∀ P ∈ N, ∀ o ∈ P, o ∉ M.vars.image r := fun P hP o ho h => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
    exact hrM x (hNM P hP _ ho)
  have hf : ∀ o ∈ M.vars.image r, ∃ f',
      ((M.glue (RankedList.halfPins f r M.vars)).item o).head = some (.pos, f') := fun o ho => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ho
    exact ⟨f, by rw [RankedList.item_glue_of_not_mem (hrM x), RankedList.item_literals hr]⟩
  have hdel := contract_sdiff_halfPins hK hU h3 h4 hH1 hM' hN' hT hTN hf
  have hMM : (RankedConfiguration.mk ((M.glue (RankedList.halfPins f r M.vars)).sdiff
      (M.vars.image r)) (hM'.sdiff _) : RankedConfiguration E Pos) =
      RankedConfiguration.mk M hM := by
    have hpos : ∀ o, o ∈ ((M.glue (RankedList.halfPins f r M.vars)).sdiff
        (M.vars.image r)).positions ↔ o ∈ M.positions := fun o => by
      simp only [RankedList.positions_sdiff, RankedList.positions_glue,
        RankedList.positions_literals, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h₁ | h₁, h₂⟩
        · exact h₁
        · exact absurd h₁ h₂
      · intro h
        exact ⟨Or.inl h, Finset.disjoint_left.1 hdM h⟩
    refine mk_eq_mk_of_eqOn (Finset.ext hpos) fun o ho => ?_
    show M.item o = (M.glue (RankedList.halfPins f r M.vars)).item o
    rw [RankedList.item_glue_of_mem ((hpos o).1 ho)]
  rw [hMM, hΦ, hΦS, Finsupp.mapDomain_finsetSum] at hdel
  rw [hdel]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finsupp.mapDomain_single]
  congr 1
  exact inst_glue_sdiff hM hH hdM (pairSupport N) (E.rep ρ)

/-! ## (A3) -/

/-- **Ground matching is finite** (Paper II at main c21fa109, Theorem 3.42(1), ALG-192, its last
clause): under (A2), if a linear contraction system on ranked lists modulo `E` with infinitely many
positions contracts by unifiers and satisfies (C3), (C4), (H1) and (H2), then `E` satisfies (A3).
Apply `contract_of_groundMatchingPairs` to the list of the pairs `[f^+(t_i), f^-(g_i)]`, for a
symbol `f` at the head of a ground term. -/
theorem _root_.Contraction.EquationalTheory.groundMatchingFinite_of_contractsByUnifiers
    [Infinite Pos] (hE : E.Regular) (hK : K.OnRankedLists) (hU : K.ContractsByUnifiers)
    (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked) (hH2 : K.DeletesRanked) :
    E.GroundMatchingFinite := by
  classical
  intro n t g ht hg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Finite.of_injective (fun _ => (0 : Fin 1)) fun γ γ' _ =>
      Subtype.ext (funext fun x => ?_)
    exact absurd x.2 (by simp)
  -- a symbol: the head of a ground term
  obtain ⟨f, -⟩ : ∃ _ : Symbol, True := by
    have h0 := (hg ⟨0, hn⟩).2
    cases hg0 : g ⟨0, hn⟩ with
    | var x =>
      rw [hg0, RankedTerm.vars_var] at h0
      exact absurd h0 (Finset.singleton_nonempty x).ne_empty
    | app f _ => exact ⟨f, trivial⟩
  -- the list of the pairs `[f^+(t_i), f^-(g_i)]`
  let e := Infinite.natEmbedding Pos
  let p : ℕ → Pos := fun i => e (2 * i)
  let q : ℕ → Pos := fun i => e (2 * i + 1)
  have hp : Function.Injective p := fun i j h => by
    have := e.injective h
    omega
  have hq : Function.Injective q := fun i j h => by
    have := e.injective h
    omega
  have hpq : ∀ i j, p i ≠ q j := fun i j h => by
    have := e.injective h
    omega
  let t' : ℕ → RankedTerm Symbol := fun i => if h : i < n then t ⟨i, h⟩ else .var 0
  let g' : ℕ → RankedTerm Symbol := fun i => if h : i < n then g ⟨i, h⟩ else .var 0
  have ht'n : ∀ i (h : i < n), t' i = t ⟨i, h⟩ := fun i h => dite_eq_left h
  have hg'n : ∀ i (h : i < n), g' i = g ⟨i, h⟩ := fun i h => dite_eq_left h
  have ht' : ∀ i, RespectsArity ar (t' i) := fun i => by
    by_cases h : i < n
    · rw [ht'n i h]
      exact ht _
    · rw [show t' i = .var 0 from dite_eq_right h]
      trivial
  have hg' : ∀ i, RespectsArity ar (g' i) := fun i => by
    by_cases h : i < n
    · rw [hg'n i h]
      exact (hg _).1
    · rw [show g' i = .var 0 from dite_eq_right h]
      trivial
  set A := RankedList.literals .pos f p (Finset.range n) t' with hAdef
  set B := RankedList.literals .neg f q (Finset.range n) g' with hBdef
  have hM : (A.glue B).Ranked ar :=
    (RankedList.ranked_literals _ f p _ ht').glue (RankedList.ranked_literals _ f q _ hg')
  have hpA : ∀ i < n, p i ∈ A.positions := fun i hi =>
    Finset.mem_image_of_mem p (Finset.mem_range.2 hi)
  have hqB : ∀ i < n, q i ∈ B.positions := fun i hi =>
    Finset.mem_image_of_mem q (Finset.mem_range.2 hi)
  have hqA : ∀ i, q i ∉ A.positions := fun i h => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact hpq j i hj
  have hitemp : ∀ i, p i ∈ A.positions → (A.glue B).item (p i) = ⟨some (.pos, f), t' i⟩ :=
    fun i h => by
      rw [RankedList.item_glue_of_mem h, hAdef, RankedList.item_literals hp]
  have hitemq : ∀ i, (A.glue B).item (q i) = ⟨some (.neg, f), g' i⟩ := fun i => by
    rw [RankedList.item_glue_of_not_mem (hqA i), hBdef, RankedList.item_literals hq]
  have hgi : ∀ i < n, RankedTerm.vars (g' i) = ∅ := fun i hi => by
    rw [hg'n i hi]
    exact (hg _).2
  have hN : K.IsMatching (RankedConfiguration.mk (A.glue B) hM) (pinPairs p q (Finset.range n)) :=
    hK.isMatching_pinPairs hp hq (fun x _ y _ => hpq x y)
      (fun x hx => ⟨Finset.mem_union_left _ (hpA x (Finset.mem_range.1 hx)), by
        rw [hitemp x (hpA x (Finset.mem_range.1 hx))]⟩)
      fun x hx => ⟨Finset.mem_union_right _ (hqB x (Finset.mem_range.1 hx)), by rw [hitemq x]⟩
  have hgr : GroundMatchingPairs (A.glue B) (pinPairs p q (Finset.range n)) := by
    intro P hP
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hP
    have hi' := Finset.mem_range.1 hi
    refine ⟨p i, q i, .pos, f, Sym2.eq_swap, by rw [hitemp i (hpA i hi')],
      by rw [hitemq i]; rfl, ?_⟩
    rw [hitemq i]
    exact hgi i hi'
  have hvars : ∀ x ∈ (A.glue B).vars, ∃ P ∈ pinPairs p q (Finset.range n), ∃ o ∈ P,
      x ∈ RankedTerm.vars ((A.glue B).item o).arg := by
    intro x hx
    obtain ⟨o, ho, hxo⟩ := RankedList.mem_vars.1 hx
    rcases Finset.mem_union.1 ho with ho | ho
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ho
      exact ⟨_, Finset.mem_image_of_mem _ hi, p i, Sym2.mem_mk_right _ _, hxo⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ho
      exact ⟨_, Finset.mem_image_of_mem _ hi, q i, Sym2.mem_mk_left _ _, hxo⟩
  have hV : (A.glue B).vars = Finset.univ.biUnion fun i : Fin n => RankedTerm.vars (t i) := by
    ext x
    rw [RankedList.mem_vars, Finset.mem_biUnion]
    constructor
    · rintro ⟨o, ho, hxo⟩
      rcases Finset.mem_union.1 ho with ho | ho
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ho
        have hi' := Finset.mem_range.1 hi
        rw [hitemp i (hpA i hi')] at hxo
        refine ⟨⟨i, hi'⟩, Finset.mem_univ _, ?_⟩
        have hxo' : x ∈ RankedTerm.vars (t' i) := hxo
        rwa [ht'n i hi'] at hxo'
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ho
        rw [hitemq i] at hxo
        have hxo' : x ∈ RankedTerm.vars (g' i) := hxo
        rw [hgi i (Finset.mem_range.1 hi)] at hxo'
        exact absurd hxo' (Finset.notMem_empty x)
    · rintro ⟨i, -, hxi⟩
      refine ⟨p i, Finset.mem_union_left _ (hpA i i.2), ?_⟩
      rw [hitemp i (hpA i i.2)]
      show x ∈ RankedTerm.vars (t' i)
      rwa [ht'n i i.2]
  obtain ⟨S, hS, -⟩ := contract_of_groundMatchingPairs hE hK hU h3 h4 hH1 hH2 hM hN hgr hvars hV
  have hmem : ∀ γ : {γ : (Finset.univ.biUnion fun i : Fin n => RankedTerm.vars (t i)) →
      E.Ground // ∀ i, E.Eqv (subst (E.rep γ) (t i)) (g i)}, γ.1 ∈ S := fun γ => by
    rw [← Finset.mem_coe, hS]
    show E.UnifiesPairs (A.glue B) (pinPairs p q (Finset.range n)) (E.rep γ.1)
    intro P hP o ho o' ho'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hP
    have hi' := Finset.mem_range.1 hi
    have h₁ : ((A.glue B).item (p i)).arg = t ⟨i, hi'⟩ := by
      rw [hitemp i (hpA i hi')]
      exact ht'n i hi'
    have h₂ : ((A.glue B).item (q i)).arg = g ⟨i, hi'⟩ := by
      rw [hitemq i]
      exact hg'n i hi'
    have key : E.Eqv (subst (E.rep γ.1) (t ⟨i, hi'⟩)) (subst (E.rep γ.1) (g ⟨i, hi'⟩)) := by
      rw [subst_of_vars_eq_empty (hg _).2]
      exact γ.2 ⟨i, hi'⟩
    rcases Sym2.mem_iff.1 ho with rfl | rfl <;> rcases Sym2.mem_iff.1 ho' with rfl | rfl
    · exact EquationalTheory.Eqv.refl _
    · rw [h₂, h₁]
      exact key.symm
    · rw [h₁, h₂]
      exact key
    · exact EquationalTheory.Eqv.refl _
  refine Finite.of_injective (fun γ => (⟨γ.1, hmem γ⟩ : S)) fun γ γ' h => Subtype.ext ?_
  have h' := congrArg Subtype.val h
  exact h'

end LinearContractionSystem

end Contraction
