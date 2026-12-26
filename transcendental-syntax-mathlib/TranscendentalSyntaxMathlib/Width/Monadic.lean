import Mathlib.Order.Lattice.Nat
import TranscendentalSyntaxMathlib.Width.MonadicBounds

/-!
# Row 7: monadic unifiers

Row 7 of Theorem 7.12 (RES-082) of Paper IV (Resources), with the proof of Appendix A.6, "Rows 7
and 8: marked contexts", parts *Gains* and *Heights*: when, for each ordered pair of partners,
the principal unifier binds each variable to a ground term or to a term with one variable that is
a product of letters, `P` satisfies (H) on `R` exactly when it satisfies `H_d` on `R`, for
`d = d_7(P) = h + h_7 + (h_7 + Δ_7) h_Φ`.

* **Components** (`lowLevel`, `lowLevel_le`, `exists_lowLevel`, `lowLevel_eq`,
  `eq_of_reachable`): the least level on the component of a vertex of a graph, which is the same
  for all the vertices of the component.
* **The family** (`AddressTree.IsFixed`, `AddressTree.Kept`, `AddressTree.monadicFamily`): from a
  family `W` that solves every link of a tree, the vertices that a fixed vertex reaches keep their
  values; any other takes its word with its last `n_0` letters removed, `n_0` the least level on
  its component, applied to `nil`.
* **Links** (`AddressTree.monadicFamily_solvesLink`): the family solves every link.
* **Heights** (`AddressTree.fixed_bound`, `AddressTree.baseOf_eq_of_adj`,
  `AddressTree.level_le_of_reachable`, `AddressTree.height_monadicFamily_le`): a kept value has
  level at most `h_7 + Δ_7` and the base of a fixed value; a shifted value has at most `Δ_7`
  letters; every argument on `R` then has height at most `d_7(P)`.
* **Row 7** (`monadic_satisfiesH_iff`, `monadic_satisfiesH_iff_printed`): the equivalence, with the
  computed bound `monadicBoundOf` and with the printed one.

Both statements are equivalences of propositions, and the computed bound is the printed one, an
equality of natural numbers (`monadicBoundOf_eq`): `h = hgt(P)`, `h_7`, `η_7`,
`n_7 = 4 Σ 3^{n_rr'}`, `Δ_7 = η_7 (1 + δ + ⋯ + δ^{n_7})` and `h_Φ` as printed, with `δ` the
largest number of positions on `R` of an index, for the letters `L`.

**Readings.** The letters are an argument `L`: any list of one-variable terms other than `y`
without common values (`OneVarTerm.Letters`), over which the free terms factor (`Monadic`). That
the paper's letters, the irreducible factors of these terms, are such a list, how they are found,
and that they are unique, stay by hand. The condition is read on the core's unifier of each
ordered pair of partners; that it does not depend on the principal unifier chosen, and the
sentence on pure terms, stay by hand.

**Departures.** The proof differs from the printed one at three places. The paths lie in a tree
matching from the start, through Proposition 7.5(1) (`exists_treeCovering_of_not_satisfiesHeight`),
where the paper lifts a path of a matching into a tree covering. A closing has gain `0` by a
potential (`Width/MonadicGains.lean`), where the paper splits its chosen edges into closed walks.
And there is no common end: a component without a fixed vertex drops the last `n_0` letters of
each word, `n_0` the least level on the component, with no proof that the words end alike; each
link still holds, as the levels at its two ends are at least `n_0`.

Uses, from the core: `Clause`, `Literal`, `Literal.arg`, `ProtectedFork.height`; `Term` with `pair`,
`subst`, `subst_congr`, `subst_id`, `subst_pair`, `subst_var`, `symbol`, `var` and `vars`. From this
package: `Width/AddressTrees.lean` (`AddressTree` with `addresses`, `down`, `label`, `Partners`,
`up` and `WellFormed`), `Width/GradedDecision.lean` (`heightsAtMost_heightBound`),
`Width/MarkedPaths.lean` (`AddressTree.SlotEdge`, `AddressTree.slotGraph` and `pick_ends`),
`Width/MarkedTrees.lean` (`AddressTree.pairEdges`, `MarkingScheme`, `placeSide`; `SchemeEdge` with
`dst`, `fwd`, `pick` and `src`), `Width/Matchings.lean` (`hgt`, `le_foldr_max`, `SatisfiesH`,
`SatisfiesHeight` and `SatisfiesHeight.satisfiesH`), `Width/MonadicBounds.lean` (`fixedHeight`,
`height_le_letterHeight`, `length_monadicProfilesOf`, `letterHeight`, `linkEdges_length`,
`linkEdges_of_partnerKey`, `mem_monadicProfilesOf`, `mem_partnerKeysOf`, `monadicBoundOf`,
`monadicBoundOf_eq`, `monadicDelta`, `monadicDeltaOf`, `monadicEtaOf`, `monadicH`, `monadicHOf`,
`monadicNOf`, `monadicProfilesOf`, `pairValue_eq`, `partnerKeysOf` and `sum_edgeBound_linkEdges`),
`Width/MonadicGains.lean` (`AddressTree.exists_pairEdges_monadic`,
`AddressTree.natAbs_levelPot_sub_le`, `AddressTree.slotGraph_adj_dir` and `levelPot`),
`Width/MonadicLevels.lean` (`OneVarTerm.baseOf`, `OneVarTerm.baseOf_subst_prod`,
`OneVarTerm.height_le_levelOf`, `OneVarTerm.Letters`, `OneVarTerm.levelOf`,
`OneVarTerm.levelOf_add_height_baseOf_le`, `OneVarTerm.levelOf_subst_prod`, `OneVarTerm.mem_wordOf`,
`OneVarTerm.wordOf` and `OneVarTerm.wordOf_subst_prod`), `Width/MonadicLinks.lean`
(`exists_freeEdge`, `exists_pairUnifier`, `freeEdge_allowed`, `freeEdge_eq_some`, `freeEdge_values`,
`freeEdges`, `mem_freeEdges`, `mem_of_head?_eq_some`, `Monadic`, `monadicScheme`, `pairUnifier`,
`sideValuation_eq_subst`, `sideValuation_sideVar`, `sideVar`, `sideVars`, `solves_of_sideVars` and
`value_of_ground`), `Width/OneVariableLinks.lean` (`OneVarTerm.subst_ofTerm`),
`Width/OneVariableTerms.lean` (`OneVarTerm` with `height`, `height_subst_prod_le`, `prod`,
`prod_append`, `subst`, `subst_mul` and `termHeight_pair`), `Width/RouteFlows.lean` (`literalAt`),
`Width/ShiftGradedClauses.lean` (`mem_of_literalAt`), `Width/StepCycleDecision.lean`
(`maxPositionsOnROf_eq`), `Width/TreeCoverings.lean` (`exists_treeCovering_of_not_satisfiesHeight`)
and `Width/TreeParts.lean` (`AddressTree.solvable_equationsAt`, `AddressTree.SolvedOn`,
`AddressTree.SolvedOn.exists_familyWithin`, `AddressTree.SolvedOn.heights`,
`AddressTree.SolvedOn.links`, `AddressTree.solves_equationsAt_iff` and `AddressTree.SolvesLink`).
From Mathlib: `Eq.trans_le`, `Fintype`, `Fintype.ofList`, `InfSet.sInf`, `LE.le.trans`,
`LE.le.trans_eq`, `List.mem_toFinset`, `List.toFinset`, `List.toFinset_card_le`, `Nat.sInf_le`,
`Nat.sInf_mem`; `Finset` with `mem_toList`, `mem_univ`, `toList` and `univ`; `SimpleGraph` with
`Adj`, `Adj.reachable`, `fromRel_adj`, `Reachable`, `Reachable.refl`, `Reachable.symm`,
`Reachable.trans`, `Walk.cons` and `Walk.nil`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification OneVarTerm

universe u v w x

variable {ι : Type u} {Symbol : Type v}

/-! ## Least levels on components -/

section Components

variable {β : Type w} {G : SimpleGraph β} {lev : β → Nat}

variable (G lev) in
/-- **The least level on the component** of the vertex `v` of the graph `G`, for the levels
`lev`. -/
noncomputable def lowLevel (v : β) : Nat :=
  sInf {n | ∃ v', G.Reachable v v' ∧ lev v' = n}

/-- The least level on a component is at most the level of each of its vertices. -/
theorem lowLevel_le {v v' : β} (h : G.Reachable v v') : lowLevel G lev v ≤ lev v' :=
  Nat.sInf_le ⟨v', h, rfl⟩

variable (G lev) in
/-- The least level on a component is the level of one of its vertices. -/
theorem exists_lowLevel (v : β) : ∃ v', G.Reachable v v' ∧ lev v' = lowLevel G lev v :=
  Nat.sInf_mem (s := {n | ∃ v', G.Reachable v v' ∧ lev v' = n}) ⟨lev v, v, .refl v, rfl⟩

/-- **The least level is the same on a component.** -/
theorem lowLevel_eq {v v' : β} (h : G.Reachable v v') : lowLevel G lev v = lowLevel G lev v' := by
  obtain ⟨w₁, h₁, e₁⟩ := exists_lowLevel G lev v
  obtain ⟨w₂, h₂, e₂⟩ := exists_lowLevel G lev v'
  refine Nat.le_antisymm ?_ ?_
  · rw [← e₂]
    exact lowLevel_le (h.trans h₂)
  · rw [← e₁]
    exact lowLevel_le (h.symm.trans h₁)

/-- **A value that agrees along the edges is the same on a component.** -/
theorem eq_of_reachable {γ : Sort x} {f : β → γ} (hf : ∀ v v', G.Adj v v' → f v = f v')
    {v v' : β} (h : G.Reachable v v') : f v = f v' := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (hf _ _ ha).trans ih

end Components

/-- A term gains at most `B` in height under a substitution whose values at its variables have
height at most `B`. -/
theorem height_subst_le_of_vars {σ : Nat → Term Symbol} {B : Nat} :
    ∀ {t : Term Symbol}, (∀ y ∈ t.vars, ProtectedFork.height (σ y) ≤ B) →
      ProtectedFork.height (t.subst σ) ≤ ProtectedFork.height t + B
  | .var y, h => Nat.le_trans (h y List.mem_cons_self) (Nat.le_add_left B _)
  | .symbol _, _ => Nat.le_add_right _ _
  | .pair a b, h => by
    have ha := height_subst_le_of_vars (t := a) fun y hy => h y (List.mem_append_left _ hy)
    have hb := height_subst_le_of_vars (t := b) fun y hy => h y (List.mem_append_right _ hy)
    simp only [Term.subst_pair, termHeight_pair]
    omega

/-- A term without variables is fixed by every substitution. -/
theorem subst_of_vars_eq_nil {t : Term Symbol} (h : t.vars = []) (σ : Nat → Term Symbol) :
    t.subst σ = t :=
  calc t.subst σ = t.subst Term.var := Term.subst_congr fun w hw => by simp [h] at hw
    _ = t := Term.subst_id _

/-- **Shortening after a word in front**: with the word `ws` in front of `w'`, the first
`|ws| + n - m` letters are `ws` followed by the first `n - m` letters of `w'`, for `m ≤ n`. -/
theorem shift_step (ws w' : List (OneVarTerm Symbol)) (g : Term Symbol) {n m : Nat}
    (hm : m ≤ n) : (prod ((ws ++ w').take (ws.length + n - m))).subst g =
      (prod ws).subst ((prod (w'.take (n - m))).subst g) := by
  rw [show ws.length + n - m = ws.length + (n - m) by omega, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, prod_append,
    subst_mul]

namespace AddressTree

/-- **A placed edge joins its ends in the graph of placed edges.** -/
theorem reachable_of_slotEdge {α : Type w} {V : Type x} {K : MarkingScheme ι V}
    {T : AddressTree ι α} {a : List α} {i : Nat} {d : Bool} {v v' : List α × V} {k : Int}
    (h : T.SlotEdge K a i d (v, v', k)) : (T.slotGraph K).Reachable v v' := by
  by_cases hv : v = v'
  · subst hv
    exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [slotGraph, SimpleGraph.fromRel_adj]
    exact ⟨hv, Or.inl ⟨a, i, d, k, h⟩⟩

/-! ## The family of row 7 -/

section Family

variable [DecidableEq Symbol] {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R]
  {L : List (OneVarTerm Symbol)} {α : Type w} (T : AddressTree ι α)

variable (P) in
/-- **A fixed vertex**: a variable of a link of the tree, placed at its address, that the core's
unifier of the pair of the link binds to a ground term. -/
def IsFixed (v : List α × Nat) : Prop :=
  ∃ (x : α) (t : List α) (b b' : Literal Symbol) (μ : Nat → Term Symbol) (u : Bool × Nat),
    x :: t ∈ T.addresses ∧ literalAt P (T.label t) (T.down (x :: t)) = some b ∧
      literalAt P (T.label (x :: t)) (T.up (x :: t)) = some b' ∧ pairUnifier b b' = some μ ∧
        u ∈ sideVars b b' ∧ (μ (sideVar u.1 u.2)).vars = [] ∧ placeSide t (x :: t) u = v

variable (P R L) in
/-- **A kept vertex**: one that a fixed vertex reaches in the graph of the free edges. -/
def Kept (v : List α × Nat) : Prop :=
  ∃ f, T.IsFixed P f ∧ (T.slotGraph (monadicScheme P R L)).Reachable f v

variable (P R L) in
open Classical in
/-- **The family of row 7** (Paper IV, Appendix A.6, row 7, *Heights*), from a family `W` that
solves every link of the tree: a kept vertex keeps its value under `W`; any other vertex takes the
word of its value with its last `n_0` letters removed, `n_0` the least level on its component,
applied to the symbol `z`, the paper's `nil`. -/
noncomputable def monadicFamily (z : Symbol) (W : List α → Nat → Term Symbol) (a : List α)
    (y : Nat) : Term Symbol :=
  if T.Kept P R L (a, y) then W a y
  else (prod ((wordOf L (W a y)).take (levelOf L (W a y) - lowLevel (T.slotGraph
    (monadicScheme P R L)) (fun v => levelOf L (W v.1 v.2)) (a, y)))).subst (.symbol z)

variable {T}

/-- A kept vertex keeps its value. -/
theorem monadicFamily_of_kept {z : Symbol} {W : List α → Nat → Term Symbol} {v : List α × Nat}
    (h : T.Kept P R L v) : T.monadicFamily P R L z W v.1 v.2 = W v.1 v.2 := by
  unfold monadicFamily
  exact ite_eq_left h

/-- Any other vertex takes its word, shortened by the least level on its component, applied to
`z`. -/
theorem monadicFamily_of_not_kept {z : Symbol} {W : List α → Nat → Term Symbol}
    {v : List α × Nat} (h : ¬ T.Kept P R L v) :
    T.monadicFamily P R L z W v.1 v.2 = (prod ((wordOf L (W v.1 v.2)).take (levelOf L (W v.1 v.2) -
      lowLevel (T.slotGraph (monadicScheme P R L)) (fun v => levelOf L (W v.1 v.2)) v))).subst
        (.symbol z) := by
  unfold monadicFamily
  exact ite_eq_right h

/-- Being kept is the same on a component. -/
theorem kept_iff {v v' : List α × Nat} (h : (T.slotGraph (monadicScheme P R L)).Reachable v v') :
    T.Kept P R L v ↔ T.Kept P R L v' :=
  ⟨fun ⟨f, hf, hr⟩ => ⟨f, hf, hr.trans h⟩, fun ⟨f, hf, hr⟩ => ⟨f, hf, hr.trans h.symm⟩⟩

/-- **The ends of a free edge of a link are joined** in the graph of the free edges, placed at the
two addresses of the link. -/
theorem reachable_of_freeEdge {x : α} {t : List α} (hxt : x :: t ∈ T.addresses)
    {b b' : Literal Symbol} (hb : literalAt P (T.label t) (T.down (x :: t)) = some b)
    (hb' : literalAt P (T.label (x :: t)) (T.up (x :: t)) = some b')
    {μ : Nat → Term Symbol} (hμ : pairUnifier b b' = some μ) {e : SchemeEdge (Bool × Nat)}
    (he : e ∈ freeEdges L μ b b') :
    (T.slotGraph (monadicScheme P R L)).Reachable (placeSide t (x :: t) e.src)
      (placeSide t (x :: t) e.dst) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hpe : T.pairEdges (monadicScheme P R L) (x :: t) = freeEdges L μ b b' :=
    linkEdges_of_partnerKey (k := (T.label t, T.down (x :: t), T.label (x :: t), T.up (x :: t)))
      hb hb' hμ
  obtain ⟨hf, -⟩ := freeEdge_allowed he
  cases hk : e.fwd with
  | none => exact absurd hk hf
  | some k =>
    refine reachable_of_slotEdge (a := x :: t) (i := i) (d := true) (k := k)
      ⟨hxt, List.cons_ne_nil x t, e, hpe ▸ hi, ?_⟩
    simp only [SchemeEdge.pick, hk, Option.map_some]
    rfl

/-- **Bases agree along the free edges**: for a family that solves every link, two vertices joined
by a free edge have values with the same base. -/
theorem baseOf_eq_of_adj (hL : Letters L) (hP : Monadic P R L) (hp : T.Partners P R)
    {W : List α → Nat → Term Symbol} (hW : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P W x t)
    {v v' : List α × Nat} (h : (T.slotGraph (monadicScheme P R L)).Adj v v') :
    baseOf L (W v.1 v.2) = baseOf L (W v'.1 v'.2) := by
  obtain ⟨a, i, d, k, ha, ha₀, e, he, hE⟩ := slotGraph_adj_dir hp h
  obtain ⟨b, b', μ, hb, hb', hR, hc, hμ, hedges⟩ := exists_pairEdges_monadic (L := L) hp ha ha₀
  have hmem : e ∈ freeEdges L μ b b' := hedges ▸ List.mem_of_getElem? he
  obtain ⟨ws, hws, -, -, -, -, hval⟩ := freeEdge_values hL hc hμ (hP hb hb' hR hc hμ) hmem
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha₀
  have hs : W (placeSide t (x :: t) e.dst).1 (placeSide t (x :: t) e.dst).2 =
      (prod ws).subst (W (placeSide t (x :: t) e.src).1 (placeSide t (x :: t) e.src).2) :=
    hval (fun s => W (if s then x :: t else t)) (hW x t ha b b' hb hb')
  have key : ∀ y, (y = e.src ∨ y = e.dst) →
      baseOf L (W (placeSide t (x :: t) y).1 (placeSide t (x :: t) y).2) =
        baseOf L (W (placeSide t (x :: t) e.src).1 (placeSide t (x :: t) e.src).2) := by
    rintro y (rfl | rfl)
    · rfl
    · rw [hs, baseOf_subst_prod hL hws]
  obtain ⟨E, hpick, hE'⟩ := Option.map_eq_some_iff.mp hE
  obtain ⟨h₁, h₂⟩ := pick_ends hpick
  have hv : v = placeSide t (x :: t) E.1 := (congrArg Prod.fst hE').symm
  have hv' : v' = placeSide t (x :: t) E.2.1 := (congrArg (fun q => q.2.1) hE').symm
  subst hv hv'
  rw [key _ h₁, key _ h₂]

/-- **The family of row 7 solves every link**, for a family `W` that solves every link. -/
theorem monadicFamily_solvesLink (hL : Letters L) (hP : Monadic P R L) (hp : T.Partners P R)
    (z : Symbol) {W : List α → Nat → Term Symbol}
    (hW : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P W x t) {x : α} {t : List α}
    (hxt : x :: t ∈ T.addresses) : T.SolvesLink P (T.monadicFamily P R L z W) x t := by
  intro b b' hb hb'
  obtain ⟨c, c', hc₁, hc₂, hR, hc⟩ := hp hxt
  obtain rfl := Option.some.inj (hb.symm.trans hc₁)
  obtain rfl := Option.some.inj (hb'.symm.trans hc₂)
  obtain ⟨μ, hμ⟩ := exists_pairUnifier hc
  have hM := hP hb hb' hR hc hμ
  have hρ₀ := hW x t hxt b b' hb hb'
  refine solves_of_sideVars (ρ := fun s => T.monadicFamily P R L z W (if s then x :: t else t))
    hμ fun u hu => ?_
  show T.monadicFamily P R L z W (placeSide t (x :: t) u).1 (placeSide t (x :: t) u).2 = _
  by_cases h0 : μ (sideVar u.1 u.2) = .var (sideVar u.1 u.2)
  · rw [h0, Term.subst_var, sideValuation_sideVar]
    rfl
  by_cases hg : (μ (sideVar u.1 u.2)).vars = []
  · have hfix : T.IsFixed P (placeSide t (x :: t) u) :=
      ⟨x, t, b, b', μ, u, hxt, hb, hb', hμ, hu, hg, rfl⟩
    rw [monadicFamily_of_kept (R := R) (L := L) ⟨_, hfix, SimpleGraph.Reachable.refl _⟩,
      subst_of_vars_eq_nil hg]
    exact value_of_ground hμ hg (ρ := fun s => W (if s then x :: t else t)) hρ₀
  obtain ⟨e, hfe⟩ := exists_freeEdge (L := L) hc hμ hu h0 hg
  obtain ⟨-, hdst, hhead, -, -⟩ := freeEdge_eq_some hfe
  have hw := mem_of_head?_eq_some hhead
  rcases hM u hu with hg' | ⟨hone, ws, hws, hprod⟩
  · exact absurd hg' hg
  have hsyn : ∀ σ : Nat → Term Symbol, (μ (sideVar u.1 u.2)).subst σ =
      (prod ws).subst (σ (sideVar e.src.1 e.src.2)) := by
    intro σ
    rw [subst_ofTerm σ fun w hw' => hone w hw' _ hw, ← hprod]
  have hW₀ : W (placeSide t (x :: t) u).1 (placeSide t (x :: t) u).2 =
      (prod ws).subst (W (placeSide t (x :: t) e.src).1 (placeSide t (x :: t) e.src).2) := by
    have h₃ := sideValuation_eq_subst hμ (ρ := fun s => W (if s then x :: t else t)) hρ₀
      (sideVar u.1 u.2)
    rwa [sideValuation_sideVar, hsyn, sideValuation_sideVar] at h₃
  rw [hsyn, sideValuation_sideVar]
  show T.monadicFamily P R L z W (placeSide t (x :: t) u).1 (placeSide t (x :: t) u).2 =
    (prod ws).subst (T.monadicFamily P R L z W (placeSide t (x :: t) e.src).1
      (placeSide t (x :: t) e.src).2)
  have hr : (T.slotGraph (monadicScheme P R L)).Reachable (placeSide t (x :: t) e.src)
      (placeSide t (x :: t) u) := hdst ▸ reachable_of_freeEdge (R := R) hxt hb hb' hμ
        (mem_freeEdges.mpr ⟨u, hu, hfe⟩)
  by_cases hk : T.Kept P R L (placeSide t (x :: t) u)
  · rw [monadicFamily_of_kept hk, monadicFamily_of_kept ((kept_iff hr).mpr hk)]
    exact hW₀
  · rw [monadicFamily_of_not_kept hk, monadicFamily_of_not_kept fun h => hk ((kept_iff hr).mp h),
      ← lowLevel_eq hr, hW₀, wordOf_subst_prod hL hws, levelOf_subst_prod hL hws]
    exact shift_step ws _ _ (lowLevel_le (SimpleGraph.Reachable.refl _))

/-! ## Heights -/

/-- **A fixed value is within `h_7`**: for a family that solves every link, the level of the value
at a fixed vertex and the height of its base add up to at most `h_7`, computed. -/
theorem fixed_bound [DecidableEq ι] {idx : List ι} (hidx : ∀ j, j ∈ idx) (hL : Letters L)
    (hp : T.Partners P R) {W : List α → Nat → Term Symbol}
    (hW : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P W x t) {f : List α × Nat}
    (hf : T.IsFixed P f) :
    levelOf L (W f.1 f.2) + ProtectedFork.height (baseOf L (W f.1 f.2)) ≤ monadicHOf P R idx := by
  obtain ⟨x, t, b, b', μ, u, hxt, hb, hb', hμ, hu, hg, rfl⟩ := hf
  obtain ⟨c, c', hc₁, hc₂, hR, hc⟩ := hp hxt
  obtain rfl := Option.some.inj (hb.symm.trans hc₁)
  obtain rfl := Option.some.inj (hb'.symm.trans hc₂)
  have hval : W (placeSide t (x :: t) u).1 (placeSide t (x :: t) u).2 = μ (sideVar u.1 u.2) :=
    value_of_ground hμ hg (ρ := fun s => W (if s then x :: t else t)) (hW x t hxt b b' hb hb')
  have hk : (T.label t, T.down (x :: t), T.label (x :: t), T.up (x :: t)) ∈
      partnerKeysOf P R idx := (mem_partnerKeysOf hidx).mpr ⟨b, b', hb, hb', hR, hc⟩
  have h₁ : ProtectedFork.height (μ (sideVar u.1 u.2)) ≤
      fixedHeight P (T.label t, T.down (x :: t), T.label (x :: t), T.up (x :: t)) := by
    unfold fixedHeight
    rw [pairValue_eq (k := (T.label t, T.down (x :: t), T.label (x :: t), T.up (x :: t))) hb hb'
      hμ]
    exact le_foldr_max (List.mem_map_of_mem (List.mem_filter.mpr ⟨hu, decide_eq_true hg⟩))
  have h₂ : fixedHeight P (T.label t, T.down (x :: t), T.label (x :: t), T.up (x :: t)) ≤
      monadicHOf P R idx := le_foldr_max (List.mem_map_of_mem hk)
  rw [hval]
  exact (levelOf_add_height_baseOf_le hL _).trans (h₁.trans h₂)

/-- **Levels change by at most `Δ_7` on a component**: for a family that solves every link, the
level at a vertex is at most the level at any vertex of its component plus `Δ_7`, computed. -/
theorem level_le_of_reachable [Fintype ι] [DecidableEq ι] {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hL : Letters L) (hP : Monadic P R L) (hH : SatisfiesH P R) (hT : T.WellFormed)
    (hp : T.Partners P R) {W : List α → Nat → Term Symbol}
    (hW : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P W x t) {v v' : List α × Nat}
    (hr : (T.slotGraph (monadicScheme P R L)).Reachable v v') :
    levelOf L (W v'.1 v'.2) ≤ levelOf L (W v.1 v.2) + monadicDeltaOf P R L idx := by
  have h := natAbs_levelPot_sub_le hL hP hH hT hp hW
    (Q := (monadicProfilesOf P R idx).toFinset) (n := monadicNOf P R idx)
    ((List.toFinset_card_le (l := monadicProfilesOf P R idx)).trans_eq length_monadicProfilesOf)
    (fun k r s₀ s₁ hk hr h₀ h₁ => List.mem_toFinset.mpr
      (mem_monadicProfilesOf hidx hk (hr.trans (linkEdges_length hk)) h₀ h₁))
    (η := monadicEtaOf P R L idx)
    (fun k hk => (sum_edgeBound_linkEdges hk).trans_le
      (le_foldr_max (List.mem_map_of_mem ((mem_partnerKeysOf hidx).mpr hk)))) hr
  rw [← maxPositionsOnROf_eq hidx] at h
  have h₁ := Int.le_natAbs (a := levelPot L W v' - levelPot L W v)
  have h₂ : ((levelPot L W v' - levelPot L W v).natAbs : Int) ≤
      (monadicDeltaOf P R L idx : Int) := Int.ofNat_le.mpr h
  simp only [levelPot] at h₁ h₂
  omega

/-- **The family of row 7 is within the bound at every vertex**: `h_7 + (h_7 + Δ_7) h_Φ`,
computed. -/
theorem height_monadicFamily_le [Fintype ι] [DecidableEq ι] {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (z : Symbol) (hL : Letters L) (hP : Monadic P R L) (hH : SatisfiesH P R) (hT : T.WellFormed)
    (hp : T.Partners P R) {W : List α → Nat → Term Symbol}
    (hW : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P W x t) (v : List α × Nat) :
    ProtectedFork.height (T.monadicFamily P R L z W v.1 v.2) ≤
      monadicHOf P R idx + (monadicHOf P R idx + monadicDeltaOf P R L idx) * letterHeight L := by
  have hk : ∀ φ ∈ L, φ.height ≤ letterHeight L := fun φ hφ => height_le_letterHeight hφ
  by_cases hkept : T.Kept P R L v
  · rw [monadicFamily_of_kept hkept]
    obtain ⟨f, hf, hr⟩ := hkept
    have hfix := fixed_bound hidx hL hp hW hf
    have hbase : baseOf L (W f.1 f.2) = baseOf L (W v.1 v.2) :=
      eq_of_reachable (f := fun v => baseOf L (W v.1 v.2))
        (fun _ _ h => baseOf_eq_of_adj hL hP hp hW h) hr
    have hlev := level_le_of_reachable hidx hL hP hH hT hp hW hr
    have hh := height_le_levelOf hL hk (W v.1 v.2)
    rw [← hbase] at hh
    have hm : levelOf L (W v.1 v.2) * letterHeight L ≤
        (monadicHOf P R idx + monadicDeltaOf P R L idx) * letterHeight L :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [monadicFamily_of_not_kept hkept]
    obtain ⟨v₀, hr₀, hv₀⟩ := exists_lowLevel (T.slotGraph (monadicScheme P R L))
      (fun v => levelOf L (W v.1 v.2)) v
    have hv₀' : levelOf L (W v₀.1 v₀.2) = lowLevel (T.slotGraph (monadicScheme P R L))
      (fun v => levelOf L (W v.1 v.2)) v := hv₀
    have hlev := level_le_of_reachable hidx hL hP hH hT hp hW hr₀.symm
    generalize hn : levelOf L (W v.1 v.2) - lowLevel (T.slotGraph (monadicScheme P R L))
      (fun v => levelOf L (W v.1 v.2)) v = n
    have h₁ := height_subst_prod_le (k := letterHeight L) (Term.symbol z)
      (l := (wordOf L (W v.1 v.2)).take n) fun φ hφ =>
        hk φ (mem_wordOf hL (List.mem_of_mem_take hφ))
    have h₂ := List.length_take_le n (wordOf L (W v.1 v.2))
    have h₃ : ((wordOf L (W v.1 v.2)).take n).length * letterHeight L ≤
        (monadicHOf P R idx + monadicDeltaOf P R L idx) * letterHeight L :=
      Nat.mul_le_mul_right _ (by omega)
    have h₄ : ProtectedFork.height (Term.symbol z : Term Symbol) = 0 := rfl
    omega

/-- **The family of row 7 is within `d_7(P)`, computed, on the whole tree**, for a family `W`
that solves every link. -/
theorem solvedOn_monadicFamily [Fintype ι] [DecidableEq ι] {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (z : Symbol) (hL : Letters L) (hP : Monadic P R L) (hH : SatisfiesH P R) (hT : T.WellFormed)
    (hp : T.Partners P R) {W : List α → Nat → Term Symbol}
    (hW : ∀ x t, x :: t ∈ T.addresses → T.SolvesLink P W x t) :
    T.SolvedOn P R (fun _ => True) (monadicBoundOf P R L idx) (T.monadicFamily P R L z W) where
  links hxt _ _ := monadicFamily_solvesLink hL hP hp z hW hxt
  heights := by
    intro a _ _ p b hb hR
    have h₁ := height_subst_le_of_vars (σ := T.monadicFamily P R L z W a) (t := b.arg)
      fun y _ => height_monadicFamily_le hidx z hL hP hH hT hp hW (a, y)
    have h₂ := heightsAtMost_heightBound (P := P) (R := R) hidx _ _ (mem_of_literalAt hb) hR
    unfold monadicBoundOf
    omega

end Family

end AddressTree

/-! ## Row 7 -/

section Row

variable [DecidableEq Symbol] {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R]
  {L : List (OneVarTerm Symbol)}

/-- **Row 7, monadic unifiers** (Theorem 7.12, RES-082, row 7 of its Table 5; Paper IV,
Appendix A.6, row 7): let the core's unifier of every ordered pair of partners be monadic over the
letters `L` (`Monadic`), one-variable terms other than `y` with no common values (`Letters`).
Then `P` satisfies (H) on `R` exactly when it satisfies `H_d` on `R`, for `d` the bound computed
from the clauses of the indices in `idx` and the letters `L`, `h + h_7 + (h_7 + Δ_7) h_Φ`
(`monadicBoundOf`). The symbol `z` plays the paper's `nil`. -/
theorem monadic_satisfiesH_iff [DecidableEq ι] {idx : List ι} (hidx : ∀ j, j ∈ idx) (z : Symbol)
    (hL : Letters L) (hP : Monadic P R L) :
    SatisfiesH P R ↔ SatisfiesHeight P R (monadicBoundOf P R L idx) := by
  refine ⟨fun hH => Classical.byContradiction fun h => ?_, SatisfiesHeight.satisfiesH⟩
  let _ : Fintype ι := Fintype.ofList idx hidx
  obtain ⟨T, hT, hp, hno⟩ := exists_treeCovering_of_not_satisfiesHeight z h
  obtain ⟨ρ, hρ⟩ := AddressTree.solvable_equationsAt hT hp hH (as := T.addresses) fun _ h => h
  exact hno ((AddressTree.solvedOn_monadicFamily hidx z hL hP hH hT hp
    (AddressTree.solves_equationsAt_iff.mp hρ)).exists_familyWithin hT z)

omit [DecidablePred R] in
/-- **Row 7 with the printed bound**: for a finite set of indices, `P` satisfies (H) on `R`
exactly when it satisfies `H_d` on `R` for `d = h + h_7 + (h_7 + Δ_7) h_Φ`, with `h = hgt(P)` and
the parts `h_7`, `Δ_7` and `h_Φ` as printed, for the letters `L`. -/
theorem monadic_satisfiesH_iff_printed [Fintype ι] (z : Symbol) (hL : Letters L)
    (hP : Monadic P R L) :
    SatisfiesH P R ↔ SatisfiesHeight P R
      (hgt P R + monadicH P R + (monadicH P R + monadicDelta P R L) * letterHeight L) := by
  classical
  have hidx : ∀ j, j ∈ (Finset.univ : Finset ι).toList :=
    fun j => Finset.mem_toList.mpr (Finset.mem_univ j)
  rw [← monadicBoundOf_eq hidx]
  exact monadic_satisfiesH_iff hidx z hL hP

end Row

end Matchings
end Contraction
