import TranscendentalSyntaxMathlib.Width.ContractionBound
import TranscendentalSyntaxMathlib.Width.TreeSummaries

/-!
# Counts for the contraction

Bounds, computed from `P`, for the third sentence of Proposition 7.15(1) "Contraction" (RES-083)
of Paper IV (Resources), Section 7.8 ("Reductions"): "P satisfies it exactly when it satisfies
H_d, for a d computed from P". The proof, Appendix A.6, takes the finitely many components and
their decorations; here their number, their heights and the size of their decorations are bounded
by numbers computed from the clauses of the indices in a list `idx` that holds every index.

* **Heights after the unifier of a shape** (`height_subst_pieceUnifier_le`,
  `length_systemPairs_equations_le`, `maxHeightOnR_shape_le`): under the principal unifier of a
  shape, a term's height grows by at most the number of pairs of the shape's equations
  (`Unifiers.Principal.height_subst_le_pairs`). The equations join the arguments at the ends of
  the links, at most `N M` of them for a bound `N` on the components and a bound `M` on the
  lengths of the clauses (`length_endpoints_le`). So the arguments on `R` of a shape have height
  at most `(N M + 1) H` after its unifier (`maxHeightOnR`, `Width/Cells.lean`) when every
  argument of `P` has at most `H` pairs.
* **The size of the decorations** (`length_occurrences_le`, `length_decorations_le`,
  `nodes_add_one_le_of_literalAt_decorations`, `sizeOnR_decorations_le`): a decoration has a
  place for each unlinked occurrence of its shape, at most `N M` of them, and each of its
  arguments on `R` is an argument on `R` of the shape after the shape's unifier, with fewer than
  `2^(B + 1)` nodes when these heights are at most `B`.
* **Computed** (`maxArgPairsOf`, `componentBoundOf`, `shapeCountOf`, `shapeHeightOf`,
  `decorationSizeOf`): for `M` the length of the longest clause (`maxPositions`) and `H` the
  largest number of pairs of an argument, without a cycle of `G_I` the components have at most
  `N = (M + 1)^(|idx| M M + 2)` instances (`card_innerComponent_le_componentBoundOf`), the shapes
  are at most `(|idx| + 1)^N ((N M)^2 + 1)^(N M)` (`card_shape_le_shapeCountOf`), their heights
  on `R` after their unifiers at most `B = (N M + 1) H` (`maxHeightOnR_shape_le_shapeHeightOf`),
  and the size on `R` of the decorations at most the number of shapes times `N M 2^(B + 1)`
  (`sizeOnR_decorations_le_decorationSizeOf`).

Readings:
* The proof bounds the components by `1 + δ + ⋯ + δ^|pos|` instances (Readings of
  `Width/InnerComponents.lean`), but not the number of shapes, their heights or the size of their
  decorations. The bounds here are crude: they count lists of instances and links
  (`exists_shapeLists`) and lists of places (`card_listsWithin_le`), and `H` takes every argument
  of `P`, not only those on `R`.
* "Computed" is read as: defined from `P` and `idx` by recursion on lists and arithmetic, so that
  Lean evaluates them (`maxPositions`, `maxArgPairsOf`). The `d` of the sentence is not computed
  here; it is computed in `Width/ContractionDecision.lean`.
* The components are bounded through "no cycle of `G_I`", which is equivalent to bounded
  components (`boundedComponents_iff`, `Width/InnerComponents.lean`) and decidable
  (`Width/InnerComponentDecision.lean`).

Uses, from the core: `Clause`, `Term`, `Interaction` with `literal`, `item`, `occurrences`,
`unlinked`, `endpoints`, `links`, `equations`, `unifier`, `resolvent` and `itemWith`,
`Interaction.item_eq_some`, `Interaction.literal_eq_some`, `Interaction.mem_equations`,
`Interaction.argument_eq_some`, `Interaction.length_endpoints`, `Interaction.length_resolventWith`,
`Interaction.unifier_principal`, `Occurrence` with `inst` and `pos`, `Literal` with `arg` and
`symbol`, `Item` with `term` and `literal`, `Item.literal?_literal`, `Item.subst`, `Item.rename`,
`slot`, `Term.rename`, `Term.subst`,
`Term.subst_id`, `Term.subst_rename`, `ProtectedFork.height`, `ResourceOverlay.nodes`,
`Staging.pieceUnifier`, `Staging.itemWith_of_literal`. From this package:
`Width/ContractionBound.lean` (`length_le_of_boundedComponents`, `length_endpoints_le`,
`card_shape_le`), `Width/Cells.lean` (`heightOnRAt`, `maxHeightOnR`, `heightOnRAt_of_literal`,
`height_le_maxHeightOnR`), `Width/TreeSummaries.lean`
(`maxPositions`, `length_le_maxPositions`), `Width/Decorations.lean` (`Shape`, `decorations`,
`getElem?_decorations`), `Width/InnerComponents.lean` (`PartnerSet`, `HasInnerCycle`,
`innerComponent`, `card_innerComponent_le`, `card_listsWithin_le`),
`Width/WalkMatchings.lean` (`Step` with the fields `index`, `entry` and `exit`, `IsStep`),
`Width/CycleRankOne.lean` (`sizeOnR`, `positionsOnR`, `mem_positionsOnR`, `argAt_of_literalAt`),
`Width/RouteFlows.lean` (`literalAt`, `argAt`, `PositionOn`, `lt_length_of_literalAt`,
`literal_eq_literalAt`), `Width/Matchings.lean` (`IsMatching`, `le_foldr_max`, `foldr_max_le`),
`Unification/UnifierHeight.lean` (`Unifiers.pairNodes`, `Unifiers.systemPairs`,
`Unifiers.height_le_pairs`, `Unifiers.length_pairNodes_subst_var`,
`Unifiers.nodes_add_one_le_pow`) and `Unification/CutHeights.lean`
(`Unifiers.Principal.height_subst_le_pairs`, `Unifiers.length_systemPairs`). From Mathlib:
`Fintype`, `Fintype.card`, `Finset`, `Finset.card`, `Finset.univ`, `Finset.card_univ`,
`Finset.range`, `Finset.card_range`, `Finset.mem_range`, `Finset.image`, `Finset.mem_image`,
`Finset.card_image_le`, `Finset.mem_product`, `Finset.card_product`, `Finset.card_le_card`,
`Finset.sum_le_card_nsmul`, `List.sum_le_length_nsmul`, `List.toFinset`, `List.mem_toFinset`,
`List.toFinset_card_le` and `smul_eq_mul`. From Lean's library, besides its types with their
constructors and fields and the rules of equality and of the connectives: `List.length`,
`List.map`, `List.mem_map`, `List.range`,
`List.mem_range`, `List.length_map`, `List.length_range`, `List.length_flatMap`,
`List.length_filter_le`, `List.length_filterMap_le`, `List.foldr`, `Option.bind_some`,
`Option.getD_none`, `Nat.le_trans`, `Nat.le_of_eq`, `Nat.le_of_succ_le`, `Nat.lt_of_lt_of_le`,
`Nat.le_refl`, `Nat.zero_le`, `Nat.le_add_right`, `Nat.add_one_mul`, `Nat.mul_assoc`,
`Nat.mul_left_comm`, `Nat.mul_le_mul_right`, `Nat.add_le_add_right`, `Nat.pow_le_pow_left`,
`Nat.pow_le_pow_right` and `Nat.succ_pos`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork ResourceOverlay

universe u v

variable {ι : Type u} {Symbol : Type v}
  {P : ι → Clause Symbol} {R : Symbol → Prop} {I : ι × Nat → ι × Nat → Prop}

/-! ## Heights after the unifier of a shape -/

/-- The argument of a literal of an interaction, renamed by its instance, has at most `H` pairs
when every argument of `P` has at most `H` pairs. -/
theorem length_pairNodes_le_of_literal {H : Nat}
    (hH : ∀ j p a, literalAt P j p = some a → (Unifiers.pairNodes a.arg).length ≤ H)
    {Δ : TranscendentalSyntax.Interaction ι} {o : Occurrence} {a : Literal Symbol}
    (ho : Δ.literal P o = some a) :
    (Unifiers.pairNodes (a.arg.rename (slot o.inst))).length ≤ H := by
  obtain ⟨i, hi, -⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ho)
  exact Nat.le_trans (Nat.le_of_eq (Unifiers.length_pairNodes_subst_var (slot o.inst) a.arg))
    (hH i o.pos a ((literal_eq_literalAt hi).symm.trans ho))

/-- **Heights after the unifier of a shape**: under the shape's principal unifier, a term's height
grows by at most the number of pairs of the shape's equations
(`Unifiers.Principal.height_subst_le_pairs`); when the shape is not solvable, its unifier is the
identity. -/
theorem height_subst_pieceUnifier_le [DecidableEq Symbol] (k : Shape P R I) (t : Term Symbol) :
    height (t.subst (Staging.pieceUnifier P Subtype.val k)) ≤
      height t + (Unifiers.systemPairs (k.1.equations P)).length := by
  unfold Staging.pieceUnifier
  cases h : k.1.unifier P with
  | none =>
    rw [Option.getD_none, Term.subst_id]
    exact Nat.le_add_right _ _
  | some μ => exact Unifiers.Principal.height_subst_le_pairs (Interaction.unifier_principal h) t

/-- **The pairs of the equations of a shape** are at most `N M H`, for a bound `N` on the
components, a bound `M` on the lengths of the clauses and a bound `H` on the pairs of an argument:
each equation joins the arguments at the two ends of a link, and the ends are at most `N M`
(`length_endpoints_le`). -/
theorem length_systemPairs_equations_le {N M H : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M)
    (hH : ∀ j p a, literalAt P j p = some a → (Unifiers.pairNodes a.arg).length ≤ H)
    (k : Shape P R I) : (Unifiers.systemPairs (k.1.equations P)).length ≤ N * M * H := by
  have hE : ∀ x ∈ (k.1.equations P).map fun e =>
      (Unifiers.pairNodes e.1).length + (Unifiers.pairNodes e.2).length, x ≤ 2 * H := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l, -, h₁, h₂⟩ := Interaction.mem_equations.1 he
    obtain ⟨a, ha, ea⟩ := Interaction.argument_eq_some.1 h₁
    obtain ⟨b, hb, eb⟩ := Interaction.argument_eq_some.1 h₂
    rw [← ea, ← eb]
    have := length_pairNodes_le_of_literal hH ha
    have := length_pairNodes_le_of_literal hH hb
    omega
  rw [Unifiers.length_systemPairs]
  have h₁ := List.sum_le_length_nsmul _ _ hE
  rw [List.length_map, smul_eq_mul] at h₁
  have h₂ : (k.1.equations P).length ≤ k.1.links.length := List.length_filterMap_le _ _
  have h₃ := Interaction.length_endpoints k.1
  calc _ ≤ (k.1.equations P).length * (2 * H) := h₁
    _ ≤ k.1.links.length * (2 * H) := Nat.mul_le_mul_right _ h₂
    _ = k.1.endpoints.length * H := by rw [h₃, Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ N * M * H := Nat.mul_le_mul_right _ (length_endpoints_le hN hM k)

/-- **The heights on `R` of a shape are at most `(N M + 1) H`** after the shape's unifier, for a
bound `N` on the components, a bound `M` on the lengths of the clauses and a bound `H` on the
pairs of an argument: an argument has height at most its number of pairs
(`Unifiers.height_le_pairs`), and the shape's unifier adds at most the pairs of its equations. -/
theorem maxHeightOnR_shape_le [DecidableEq Symbol] [DecidablePred R] {N M H : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M)
    (hH : ∀ j p a, literalAt P j p = some a → (Unifiers.pairNodes a.arg).length ≤ H)
    (k : Shape P R I) :
    maxHeightOnR P R k.1 (Staging.pieceUnifier P Subtype.val k) ≤ (N * M + 1) * H := by
  unfold maxHeightOnR
  refine foldr_max_le fun x hx => ?_
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
  cases ho : k.1.literal P o with
  | none => simp [heightOnRAt, ho]
  | some a =>
    by_cases hR : R a.symbol
    · rw [heightOnRAt_of_literal ho hR]
      have h₁ := height_subst_pieceUnifier_le k (a.arg.rename (slot o.inst))
      have h₂ := Nat.le_trans (Unifiers.height_le_pairs (a.arg.rename (slot o.inst)))
        (length_pairNodes_le_of_literal hH ho)
      have h₃ := length_systemPairs_equations_le hN hM hH k
      rw [Nat.add_one_mul]
      omega
    · simp [heightOnRAt, ho, hR]

/-! ## The size of the decorations -/

/-- **A shape has at most `N M` occurrences**: at most `N` instances, each of a clause of at most
`M` places. -/
theorem length_occurrences_le {N M : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M) (k : Shape P R I) : (k.1.occurrences P).length ≤ N * M := by
  unfold Interaction.occurrences
  rw [List.length_flatMap]
  refine Nat.le_trans (List.sum_le_length_nsmul _ M fun x hx => ?_) ?_
  · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
    split
    · rw [List.length_map, List.length_range]
      exact hM _
    · exact Nat.zero_le _
  · rw [List.length_map, List.length_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (length_le_of_boundedComponents hN k)

/-- **A decoration has at most `N M` places**, one for each unlinked occurrence of its shape. -/
theorem length_decorations_le [DecidableEq Symbol] {N M : Nat}
    (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M) (k : Shape P R I) : (decorations P R I k).length ≤ N * M := by
  unfold decorations Interaction.resolvent
  rw [Interaction.length_resolventWith]
  unfold Interaction.unlinked
  exact Nat.le_trans (List.length_filter_le _ _) (length_occurrences_le hN hM k)

/-- **An argument on `R` of a decoration has fewer than `2^(h + 1)` nodes**, for `h` the largest
height on `R` of its shape after the shape's unifier: it is an argument of the shape after that
unifier (`height_le_maxHeightOnR`), and a term of height `h` has fewer than `2^(h + 1)` nodes
(`Unifiers.nodes_add_one_le_pow`). -/
theorem nodes_add_one_le_of_literalAt_decorations [DecidableEq Symbol] [DecidablePred R]
    (k : Shape P R I) {p : Nat} {a' : Literal Symbol}
    (h : literalAt (decorations P R I) k p = some a') (hR : R a'.symbol) :
    nodes a'.arg + 1 ≤ 2 ^ (maxHeightOnR P R k.1 (Staging.pieceUnifier P Subtype.val k) + 1) := by
  unfold literalAt at h
  rw [getElem?_decorations] at h
  cases hu : (k.1.unlinked P)[p]? with
  | none => simp [hu] at h
  | some u =>
    rw [hu, Option.bind_some] at h
    cases hx : k.1.item P u with
    | none => simp [Interaction.itemWith, hx] at h
    | some x =>
      cases x with
      | term t => simp [Interaction.itemWith, hx, Item.rename, Item.subst] at h
      | literal a =>
        have ha : k.1.literal P u = some a := Interaction.literal_eq_some.2 hx
        rw [Staging.itemWith_of_literal ha, Option.bind_some, Item.literal?_literal] at h
        cases h
        refine Nat.le_trans (Unifiers.nodes_add_one_le_pow _)
          (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.add_le_add_right ?_ 1))
        have h₁ := height_le_maxHeightOnR (μ := Staging.pieceUnifier P Subtype.val k) ha hR
        rw [Term.subst_rename] at h₁
        exact h₁

/-- **The size on `R` of the programme of the decorations is at most `|shapes| N M 2^(B + 1)`**,
for a bound `N` on the components, a bound `M` on the lengths of the clauses and a bound `B` on
the heights on `R` of the shapes after their unifiers: each decoration has at most `N M` places,
and each of its arguments on `R` fewer than `2^(B + 1)` nodes. -/
theorem sizeOnR_decorations_le [DecidableEq Symbol] [DecidablePred R] [Fintype (Shape P R I)]
    {N M B : Nat} (hN : ∀ Γ, IsMatching P R Γ → ∀ v, (innerComponent I Γ v).card ≤ N)
    (hM : ∀ j, (P j).length ≤ M)
    (hB : ∀ k : Shape P R I, maxHeightOnR P R k.1 (Staging.pieceUnifier P Subtype.val k) ≤ B) :
    sizeOnR (decorations P R I) R ≤ Fintype.card (Shape P R I) * (N * M * 2 ^ (B + 1)) := by
  unfold sizeOnR
  refine Nat.le_trans (Finset.sum_le_card_nsmul Finset.univ _ (N * M * 2 ^ (B + 1))
    fun k _ => ?_) (by simp only [smul_eq_mul, Finset.card_univ, Nat.le_refl])
  refine Nat.le_trans (Finset.sum_le_card_nsmul _ _ (2 ^ (B + 1)) fun p hp => ?_) ?_
  · obtain ⟨a', ha', hR⟩ := mem_positionsOnR.1 hp
    rw [argAt_of_literalAt ha']
    have h₁ := nodes_add_one_le_of_literalAt_decorations k ha' hR
    have h₂ : 2 ^ (maxHeightOnR P R k.1 (Staging.pieceUnifier P Subtype.val k) + 1) ≤
        2 ^ (B + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.add_le_add_right (hB k) 1)
    exact Nat.le_trans (Nat.le_of_succ_le h₁) h₂
  · rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ (Nat.le_trans ?_ (length_decorations_le hN hM k))
    have hsub : positionsOnR (decorations P R I) R k ⊆
        Finset.range (decorations P R I k).length := fun p hp => by
      obtain ⟨_, ha, -⟩ := mem_positionsOnR.1 hp
      exact Finset.mem_range.2 (lt_length_of_literalAt ha)
    exact Nat.le_trans (Finset.card_le_card hsub) (Nat.le_of_eq (Finset.card_range _))

/-! ## Computed bounds -/

variable (P) in
/-- **The largest number of pairs of an argument of `P`, computed** from the clauses of the
indices in `idx`, over every literal, on `R` or not. -/
def maxArgPairsOf (idx : List ι) : Nat :=
  (idx.map fun j => ((List.range (P j).length).map fun p =>
    (Unifiers.pairNodes (argAt P j p)).length).foldr max 0).foldr max 0

/-- Every argument of `P` has at most `maxArgPairsOf P idx` pairs when `idx` holds every index. -/
theorem length_pairNodes_le_maxArgPairsOf {idx : List ι} (hidx : ∀ j, j ∈ idx) {j : ι} {p : Nat}
    {a : Literal Symbol} (h : literalAt P j p = some a) :
    (Unifiers.pairNodes a.arg).length ≤ maxArgPairsOf P idx := by
  unfold maxArgPairsOf
  rw [← argAt_of_literalAt h]
  exact Nat.le_trans
    (le_foldr_max (List.mem_map.2 ⟨p, List.mem_range.2 (lt_length_of_literalAt h), rfl⟩))
    (le_foldr_max (List.mem_map.2 ⟨j, hidx j, rfl⟩))

variable (P) in
/-- **The bound on the components, computed**: `(M + 1)^(|idx| M M + 2)`, for `M` the length of
the longest clause of an index in `idx` (`maxPositions`). -/
def componentBoundOf (idx : List ι) : Nat :=
  (maxPositions P idx + 1) ^ (idx.length * maxPositions P idx * maxPositions P idx + 2)

/-- **Without a cycle of `G_I`, a component has at most `componentBoundOf P idx` instances**, when
`idx` holds every index: the steps are at most `|idx| M M`, and the places of the positions on `R`
lie below `M` (`card_innerComponent_le`, `card_listsWithin_le`). -/
theorem card_innerComponent_le_componentBoundOf {idx : List ι} (hidx : ∀ j, j ∈ idx)
    (hI : PartnerSet P R I) (hc : ¬ HasInnerCycle P R I)
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) (v : Nat) :
    (innerComponent I Γ v).card ≤ componentBoundOf P idx := by
  classical
  have hlt : ∀ {j p}, PositionOn P R j p → p < maxPositions P idx := fun hp => by
    obtain ⟨_, ha, -⟩ := hp
    exact Nat.lt_of_lt_of_le (lt_length_of_literalAt ha) (length_le_maxPositions (hidx _))
  obtain ⟨F, hF, hFc⟩ : ∃ F : Finset (Step ι), (∀ s, IsStep P R s → s ∈ F) ∧
      F.card ≤ idx.length * maxPositions P idx * maxPositions P idx := by
    refine ⟨(idx.toFinset ×ˢ (Finset.range (maxPositions P idx) ×ˢ
      Finset.range (maxPositions P idx))).image fun q => (⟨q.1, q.2.1, q.2.2⟩ : Step ι),
      fun s hs => Finset.mem_image.2 ⟨(s.index, s.entry, s.exit), ?_, rfl⟩, ?_⟩
    · exact Finset.mem_product.2 ⟨List.mem_toFinset.2 (hidx _), Finset.mem_product.2
        ⟨Finset.mem_range.2 (hlt hs.1), Finset.mem_range.2 (hlt hs.2.1)⟩⟩
    · refine Nat.le_trans Finset.card_image_le ?_
      rw [Finset.card_product, Finset.card_product, Finset.card_range, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (List.toFinset_card_le idx))
  refine Nat.le_trans (card_innerComponent_le hI hc hF
    (fun _ _ hp => Finset.mem_range.2 (hlt hp)) hΓ v) (Nat.le_trans (card_listsWithin_le _ _) ?_)
  rw [Finset.card_range]
  unfold componentBoundOf
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right hFc 2)

variable (P) in
/-- **The number of shapes, bounded and computed**: `(|idx| + 1)^N ((N M)^2 + 1)^(N M)`, for `N`
the bound on the components (`componentBoundOf`) and `M` the length of the longest clause. -/
def shapeCountOf (idx : List ι) : Nat :=
  (idx.length + 1) ^ componentBoundOf P idx *
    ((componentBoundOf P idx * maxPositions P idx) ^ 2 + 1) ^
      (componentBoundOf P idx * maxPositions P idx)

/-- **Without a cycle of `G_I`, there are at most `shapeCountOf P idx` shapes**, when `idx` holds
every index (`card_shape_le`). -/
theorem card_shape_le_shapeCountOf [Fintype ι] [Fintype (Shape P R I)] {idx : List ι}
    (hidx : ∀ j, j ∈ idx) (hI : PartnerSet P R I) (hc : ¬ HasInnerCycle P R I) :
    Fintype.card (Shape P R I) ≤ shapeCountOf P idx := by
  classical
  unfold shapeCountOf
  refine Nat.le_trans (card_shape_le
    (fun _ hΓ v => card_innerComponent_le_componentBoundOf hidx hI hc hΓ v)
    fun j => length_le_maxPositions (hidx j)) ?_
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) _)
  rw [← Finset.card_univ]
  exact Nat.le_trans (Finset.card_le_card fun j _ => List.mem_toFinset.2 (hidx j))
    (List.toFinset_card_le idx)

variable (P) in
/-- **The heights on `R` of the shapes, bounded and computed**: `(N M + 1) H`, for `N` the bound
on the components, `M` the length of the longest clause and `H` the largest number of pairs of an
argument (`maxArgPairsOf`). -/
def shapeHeightOf (idx : List ι) : Nat :=
  (componentBoundOf P idx * maxPositions P idx + 1) * maxArgPairsOf P idx

/-- **Without a cycle of `G_I`, the arguments on `R` of every shape have height at most
`shapeHeightOf P idx` after the shape's unifier**, when `idx` holds every index
(`maxHeightOnR_shape_le`). -/
theorem maxHeightOnR_shape_le_shapeHeightOf [DecidableEq Symbol] [DecidablePred R]
    {idx : List ι} (hidx : ∀ j, j ∈ idx) (hI : PartnerSet P R I) (hc : ¬ HasInnerCycle P R I)
    (k : Shape P R I) :
    maxHeightOnR P R k.1 (Staging.pieceUnifier P Subtype.val k) ≤ shapeHeightOf P idx :=
  maxHeightOnR_shape_le (fun _ hΓ v => card_innerComponent_le_componentBoundOf hidx hI hc hΓ v)
    (fun j => length_le_maxPositions (hidx j))
    (fun _ _ _ h => length_pairNodes_le_maxArgPairsOf hidx h) k

variable (P) in
/-- **The size on `R` of the decorations, bounded and computed**: the number of shapes times
`N M 2^(B + 1)`, for `N` the bound on the components, `M` the length of the longest clause and
`B` the bound on the heights on `R` of the shapes (`shapeHeightOf`). -/
def decorationSizeOf (idx : List ι) : Nat :=
  shapeCountOf P idx *
    (componentBoundOf P idx * maxPositions P idx * 2 ^ (shapeHeightOf P idx + 1))

/-- **Without a cycle of `G_I`, the size on `R` of the programme of the decorations is at most
`decorationSizeOf P idx`**, when `idx` holds every index (`sizeOnR_decorations_le`). -/
theorem sizeOnR_decorations_le_decorationSizeOf [DecidableEq Symbol] [Fintype ι]
    [Fintype (Shape P R I)] {idx : List ι} (hidx : ∀ j, j ∈ idx) (hI : PartnerSet P R I)
    (hc : ¬ HasInnerCycle P R I) : sizeOnR (decorations P R I) R ≤ decorationSizeOf P idx := by
  classical
  exact Nat.le_trans (sizeOnR_decorations_le
      (fun _ hΓ v => card_innerComponent_le_componentBoundOf hidx hI hc hΓ v)
      (fun j => length_le_maxPositions (hidx j)) (maxHeightOnR_shape_le_shapeHeightOf hidx hI hc))
    (Nat.mul_le_mul_right _ (card_shape_le_shapeCountOf hidx hI hc))

end Matchings
end Contraction
