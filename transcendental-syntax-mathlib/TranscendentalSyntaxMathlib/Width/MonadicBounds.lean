import TranscendentalSyntaxMathlib.Width.MonadicGains
import TranscendentalSyntaxMathlib.Width.PureArgumentsDecision

/-!
# The bound of row 7

The parts of the bound `d_7(P) = h + h_7 + (h_7 + Δ_7) h_Φ` of row 7 of Theorem 7.12 (RES-082) of
Paper IV (Resources), Appendix A.6, "Rows 7 and 8: marked contexts", parts *Gains* and *Heights*
of the proof of row 7, read on the core's unifier of each ordered pair of partners and on the
letters `L`.

* **The pairs** (`pairValue`, `freeBindings`, `PartnerKey`, `partnerB`, `partnerKeys`,
  `partnerKeysOf`): the ordered pairs `(r, r')` of positions on `R` whose literals are partners,
  as keys `(j, p, j', p')`, found by the core's unifier (`partnerB_iff`); the free bindings of a
  pair are the variables of the pair that its unifier binds to a term other than the variable
  itself with a variable.
* **The printed parts** (`freeCount`, `levelSum`, `fixedHeight`, `letterHeight`, `monadicN`,
  `monadicEta`, `monadicH`, `monadicDelta`): `n_{rr'}`, the number of free bindings of `(r, r')`;
  the sum of the levels of the terms of the free bindings of a pair, whose largest value is
  `η_7`; the largest height `h_7` of a ground term of a fixed binding; the largest height `h_Φ`
  of a letter; `n_7 = 4 Σ_{(r, r')} 3^{n_{rr'}}`; and `Δ_7 = η_7 (1 + δ + ⋯ + δ^{n_7})`.
* **The computed bound** (`monadicNOf`, `monadicEtaOf`, `monadicHOf`, `monadicDeltaOf`,
  `monadicBoundOf`): the same parts computed from the clauses of the indices in a list `idx`;
  with every index listed, `monadicBoundOf` is `h + h_7 + (h_7 + Δ_7) h_Φ` with the printed parts
  (`monadicBoundOf_eq`).
* **The scheme of a pair** (`linkEdges_length`, `sum_edgeBound_linkEdges`): on a pair of partners,
  the scheme of row 7 has one link edge for each free binding, and the largest gains of its link
  edges add up to the sum of the levels of the terms of its free bindings.
* **The profiles** (`recordsOfLength`, `monadicProfilesOf`): the profiles of keys of partners
  with records of the right length and at most one source and one sink, `n_7` of them
  (`length_monadicProfilesOf`, `mem_monadicProfilesOf`).

**Readings.** The sum over `(r, r')` in `n_7` is read over ordered pairs of positions on `R` whose
literals are partners, the keys of the profiles. The level of the term of a free binding is that
of the term read in `y` over the letters `L` (`OneVarTerm.levelIn`).

Uses, from the core: `Clause`, `ProtectedFork.height`; `Literal` with `Complementary`, `sign` and
`symbol`; `Term` with `var` and `vars`. From this package: `Width/CycleRankOne.lean` (`keysOnR`,
`maxPositionsOnR` and `mem_keysOnR`), `Width/GradedDecision.lean` (`heightBound`),
`Width/MarkedPaths.lean` (`edgeBound`), `Width/MarkedTrees.lean` (`MarkingScheme.linkEdges`),
`Width/Matchings.lean` (`foldr_max_le`, `hgt` and `le_foldr_max`), `Width/MonadicGains.lean`
(`PartnerKey`), `Width/MonadicLevels.lean` (`OneVarTerm.levelIn`), `Width/MonadicLinks.lean`
(`exists_freeEdge`, `exists_pairUnifier`, `freeEdge`, `freeEdge_eq_some`, `freeEdges`,
`monadicScheme`, `pairEdgesOf`, `pairEdgesOf_some`, `pairUnifier`, `pairUnifier_isSome_iff`,
`sideVar` and `sideVars`), `Width/OneVariableLinks.lean` (`OneVarTerm.ofTerm`),
`Width/OneVariableTerms.lean` (`OneVarTerm` and `OneVarTerm.height`),
`Width/PureArgumentsDecision.lean` (`heightBound_eq_hgt`), `Width/RouteFlows.lean` (`literalAt`) and
`Width/StepCycleDecision.lean` (`maxPositionsOnROf`, `maxPositionsOnROf_eq`, `mem_positionsOnRList`,
`nodup_positionsOnRList` and `positionsOnRList`). From Mathlib: `Fintype`, `List.mem_toFinset`,
`List.Nodup.filter`, `List.Nodup.map`, `List.Nodup.pairwise_of_forall_ne`, `List.nodup_flatMap`,
`List.sum_toFinset`, `List.toFinset`; `Finset` with `filter`, `image`, `le_sup`, `mem_filter`,
`mem_image`, `mem_product`, `range`, `sup` and `sup_le`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification OneVarTerm

universe u v

variable {ι : Type u} {Symbol : Type v} [DecidableEq Symbol]

/-! ## Pairs and their bindings -/

section Pairs

variable (P : ι → Clause Symbol)

/-- **A number read on the pair of a key** under the core's unifier: `f b b' μ` for the literals
`b` and `b'` at the two positions of the key `(j, p, j', p')` and the core's unifier `μ` of their
pair; `0` when a position holds no literal or the unifier fails. -/
def pairValue (f : Literal Symbol → Literal Symbol → (Nat → Term Symbol) → Nat)
    (k : ι × Nat × ι × Nat) : Nat :=
  match literalAt P k.1 k.2.1, literalAt P k.2.2.1 k.2.2.2 with
  | some b, some b' => match pairUnifier b b' with
    | some μ => f b b' μ
    | none => 0
  | _, _ => 0

/-- **The free bindings of a pair** under the unifier `μ`: the variables of the pair that `μ` binds
to a term other than the variable itself with a variable. -/
def freeBindings (b b' : Literal Symbol) (μ : Nat → Term Symbol) : List (Bool × Nat) :=
  (sideVars b b').filter fun u =>
    μ (sideVar u.1 u.2) ≠ .var (sideVar u.1 u.2) ∧ (μ (sideVar u.1 u.2)).vars ≠ []

/-- **`n_{rr'}`**: the number of free bindings of the pair of a key. -/
def freeCount (k : ι × Nat × ι × Nat) : Nat :=
  pairValue P (fun b b' μ => (freeBindings b b' μ).length) k

/-- **The sum of the levels of the terms of the free bindings** of the pair of a key, each term
read in `y` (`ofTerm`) and factored over the letters `L` (`levelIn`). -/
def levelSum (L : List (OneVarTerm Symbol)) (k : ι × Nat × ι × Nat) : Nat :=
  pairValue P (fun b b' μ =>
    ((freeBindings b b' μ).map fun u => levelIn L (ofTerm (μ (sideVar u.1 u.2)))).sum) k

/-- **The largest height of a ground term of a fixed binding** of the pair of a key. -/
def fixedHeight (k : ι × Nat × ι × Nat) : Nat :=
  pairValue P (fun b b' μ => (((sideVars b b').filter fun u => (μ (sideVar u.1 u.2)).vars = []).map
    fun u => ProtectedFork.height (μ (sideVar u.1 u.2))).foldr max 0) k

variable {P}

/-- On a key holding two literals whose pair the core's unifier solves, `pairValue` reads that
pair. -/
theorem pairValue_eq {f : Literal Symbol → Literal Symbol → (Nat → Term Symbol) → Nat}
    {k : ι × Nat × ι × Nat} {b b' : Literal Symbol} {μ : Nat → Term Symbol}
    (hb : literalAt P k.1 k.2.1 = some b) (hb' : literalAt P k.2.2.1 k.2.2.2 = some b')
    (hμ : pairUnifier b b' = some μ) : pairValue P f k = f b b' μ := by
  simp only [pairValue, hb, hb', hμ]

end Pairs

/-- **`h_Φ`**: the largest height of a letter. -/
def letterHeight (L : List (OneVarTerm Symbol)) : Nat :=
  (L.map OneVarTerm.height).foldr max 0

omit [DecidableEq Symbol] in
/-- Every letter has height at most `h_Φ`. -/
theorem height_le_letterHeight {L : List (OneVarTerm Symbol)} {φ : OneVarTerm Symbol}
    (h : φ ∈ L) : φ.height ≤ letterHeight L :=
  le_foldr_max (List.mem_map_of_mem h)

/-! ## The scheme on a pair -/

section Scheme

variable {L : List (OneVarTerm Symbol)}

/-- **The largest gains of the free edges are the levels of the free terms**: on the variables of
a pair of partners, the free edges, each with its largest gain, are the free bindings, each with
the level of its term. -/
theorem map_edgeBound_freeEdges {b b' : Literal Symbol} (hc : b.Complementary b')
    {μ : Nat → Term Symbol} (hμ : pairUnifier b b' = some μ) :
    ∀ l : List (Bool × Nat), (∀ u ∈ l, u ∈ sideVars b b') →
      (l.filterMap (freeEdge L μ)).map edgeBound =
        (l.filter fun u => μ (sideVar u.1 u.2) ≠ .var (sideVar u.1 u.2) ∧
          (μ (sideVar u.1 u.2)).vars ≠ []).map fun u => levelIn L (ofTerm (μ (sideVar u.1 u.2)))
  | [], _ => rfl
  | u :: l, h => by
    have ih := map_edgeBound_freeEdges hc hμ l fun u' hu' => h u' (List.mem_cons_of_mem u hu')
    by_cases h0 : μ (sideVar u.1 u.2) = .var (sideVar u.1 u.2)
    · have hn : freeEdge L μ u = none := by
        unfold freeEdge
        exact ite_eq_left h0
      simp [hn, h0, ih]
    · by_cases hv : (μ (sideVar u.1 u.2)).vars = []
      · have hn : freeEdge L μ u = none := by
          unfold freeEdge
          rw [ite_eq_right h0, hv]
          rfl
        simp [hn, h0, hv, ih]
      · obtain ⟨e, he⟩ := exists_freeEdge (L := L) hc hμ (h u List.mem_cons_self) h0 hv
        obtain ⟨-, -, -, hfwd, hbwd⟩ := freeEdge_eq_some he
        simp [he, h0, hv, ih, edgeBound, hfwd, hbwd]

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R]

/-- **The link edges of a key of partners** are the free edges of the core's unifier of its
pair. -/
theorem linkEdges_of_partnerKey {k : ι × Nat × ι × Nat} {b b' : Literal Symbol}
    {μ : Nat → Term Symbol} (hb : literalAt P k.1 k.2.1 = some b)
    (hb' : literalAt P k.2.2.1 k.2.2.2 = some b') (hμ : pairUnifier b b' = some μ) :
    (monadicScheme P R L).linkEdges k.1 k.2.1 k.2.2.1 k.2.2.2 = freeEdges L μ b b' := by
  show pairEdgesOf L (literalAt P k.1 k.2.1) (literalAt P k.2.2.1 k.2.2.2) = _
  rw [hb, hb']
  exact pairEdgesOf_some hμ

/-- **One link edge for each free binding**: on a key of partners, the scheme of row 7 has
`n_{rr'}` link edges. -/
theorem linkEdges_length {k : ι × Nat × ι × Nat} (hk : PartnerKey P R k) :
    ((monadicScheme P R L).linkEdges k.1 k.2.1 k.2.2.1 k.2.2.2).length = freeCount P k := by
  obtain ⟨b, b', hb, hb', -, hc⟩ := hk
  obtain ⟨μ, hμ⟩ := exists_pairUnifier hc
  rw [linkEdges_of_partnerKey hb hb' hμ, freeCount, pairValue_eq hb hb' hμ]
  have e := congrArg List.length
    (map_edgeBound_freeEdges (L := L) hc hμ (sideVars b b') fun u hu => hu)
  simpa only [List.length_map, freeEdges, freeBindings] using e

/-- **The largest gains of the link edges of a key of partners** add up to the sum of the levels
of the terms of its free bindings. -/
theorem sum_edgeBound_linkEdges {k : ι × Nat × ι × Nat} (hk : PartnerKey P R k) :
    (((monadicScheme P R L).linkEdges k.1 k.2.1 k.2.2.1 k.2.2.2).map edgeBound).sum =
      levelSum P L k := by
  obtain ⟨b, b', hb, hb', -, hc⟩ := hk
  obtain ⟨μ, hμ⟩ := exists_pairUnifier hc
  rw [linkEdges_of_partnerKey hb hb' hμ, levelSum, pairValue_eq hb hb' hμ, freeEdges,
    map_edgeBound_freeEdges hc hμ (sideVars b b') fun u hu => hu]
  rfl

end Scheme

/-! ## The keys of partners -/

section PartnerKeys

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [Fintype ι]

open scoped Classical in
/-- **The ordered pairs of partners `(r, r')`**: the keys of two positions on `R` whose literals
are partners. -/
noncomputable def partnerKeys : Finset (ι × Nat × ι × Nat) :=
  ((keysOnR P R ×ˢ keysOnR P R).image fun q => (q.1.1, q.1.2, q.2.1, q.2.2)).filter
    (PartnerKey P R)

variable {P R}

omit [DecidableEq Symbol] in
/-- The ordered pairs of partners are the keys of partners. -/
theorem mem_partnerKeys {k : ι × Nat × ι × Nat} : k ∈ partnerKeys P R ↔ PartnerKey P R k := by
  classical
  unfold partnerKeys
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨b, b', hb, hb', hR, hc⟩ := h
  exact Finset.mem_image.mpr ⟨((k.1, k.2.1), (k.2.2.1, k.2.2.2)),
    Finset.mem_product.mpr ⟨mem_keysOnR ⟨b, hb, hR⟩, mem_keysOnR ⟨b', hb', hc.2.1 ▸ hR⟩⟩, rfl⟩

end PartnerKeys

section Keys

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- **Whether a key holds partners on `R`**, read from its literals with the core's unifier. -/
def partnerB (k : ι × Nat × ι × Nat) : Bool :=
  match literalAt P k.1 k.2.1, literalAt P k.2.2.1 k.2.2.2 with
  | some b, some b' => decide (R b.symbol) && decide (b.sign ≠ b'.sign) &&
      decide (b.symbol = b'.symbol) && (pairUnifier b b').isSome
  | _, _ => false

variable {P R}

/-- **The check of partners is correct**: `partnerB` passes exactly on the keys of partners. -/
theorem partnerB_iff {k : ι × Nat × ι × Nat} : partnerB P R k = true ↔ PartnerKey P R k := by
  unfold partnerB PartnerKey
  cases hb : literalAt P k.1 k.2.1 with
  | none => simp
  | some b =>
    cases hb' : literalAt P k.2.2.1 k.2.2.2 with
    | none => simp
    | some b' =>
      constructor
      · intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hR, hs⟩, hf⟩, hu⟩ := h
        exact ⟨b, b', rfl, rfl, hR, (pairUnifier_isSome_iff hs hf).mp hu⟩
      · rintro ⟨c, c', hc₁, hc₂, hR, hc⟩
        cases hc₁
        cases hc₂
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hR, hc.1⟩, hc.2.1⟩, (pairUnifier_isSome_iff hc.1 hc.2.1).mpr hc⟩

variable (P R) [DecidableEq ι] (idx : List ι)

/-- **The keys of partners, listed** from the positions on `R` of the indices in `idx`. -/
def partnerKeysOf : List (ι × Nat × ι × Nat) :=
  ((positionsOnRList P R idx).flatMap fun q =>
    (positionsOnRList P R idx).map fun q' => (q.1, q.2, q'.1, q'.2)).filter (partnerB P R)

variable {P R idx}

/-- **`partnerKeysOf` lists the keys of partners**, when `idx` lists every index. -/
theorem mem_partnerKeysOf (hidx : ∀ j, j ∈ idx) {k : ι × Nat × ι × Nat} :
    k ∈ partnerKeysOf P R idx ↔ PartnerKey P R k := by
  unfold partnerKeysOf
  rw [List.mem_filter, partnerB_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨b, b', hb, hb', hR, hc⟩ := h
  refine List.mem_flatMap.mpr ⟨(k.1, k.2.1), mem_positionsOnRList.mpr ⟨hidx _, b, hb, hR⟩,
    List.mem_map.mpr ⟨(k.2.2.1, k.2.2.2),
      mem_positionsOnRList.mpr ⟨hidx _, b', hb', hc.2.1 ▸ hR⟩, rfl⟩⟩

variable (P R idx) in
/-- `partnerKeysOf` lists each key once. -/
theorem nodup_partnerKeysOf : (partnerKeysOf P R idx).Nodup := by
  have hnd := nodup_positionsOnRList (P := P) (R := R) idx
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun q _ => hnd.map fun q₁ q₂ h => ?_,
    hnd.pairwise_of_forall_ne fun q _ q' _ hne => ?_⟩)
  · exact (Prod.mk.inj (Prod.mk.inj h).2).2
  · intro x hx hx'
    obtain ⟨q₁, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q₂, -, h⟩ := List.mem_map.mp hx'
    have h₁ := Prod.mk.inj h
    exact hne (Prod.ext h₁.1.symm (Prod.mk.inj h₁.2).1.symm)

variable [Fintype ι]

/-- As a set, `partnerKeysOf` is `partnerKeys`, when `idx` lists every index. -/
theorem toFinset_partnerKeysOf (hidx : ∀ j, j ∈ idx) :
    (partnerKeysOf P R idx).toFinset = partnerKeys P R := by
  ext k
  rw [List.mem_toFinset, mem_partnerKeysOf hidx, mem_partnerKeys]

end Keys

/-! ## The printed parts and the computed bound -/

/-- The largest value of `f` on a list is its largest value on the set of the list. -/
theorem foldr_max_map_eq_sup {β : Type*} [DecidableEq β] (l : List β) (f : β → Nat) :
    (l.map f).foldr max 0 = l.toFinset.sup f := by
  refine Nat.le_antisymm (foldr_max_le fun n hn => ?_) (Finset.sup_le fun b hb => ?_)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
    exact Finset.le_sup (List.mem_toFinset.mpr hb)
  · exact le_foldr_max (List.mem_map_of_mem (List.mem_toFinset.mp hb))

section Bound

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
  (L : List (OneVarTerm Symbol))

section Printed

variable [Fintype ι]

/-- **`n_7 = 4 Σ_{(r, r')} 3^{n_{rr'}}`**, over the ordered pairs of partners. -/
noncomputable def monadicN : Nat :=
  4 * ∑ k ∈ partnerKeys P R, 3 ^ freeCount P k

/-- **`η_7`**: the largest sum of the levels of the terms of the free bindings of one pair. -/
noncomputable def monadicEta : Nat :=
  (partnerKeys P R).sup (levelSum P L)

/-- **`h_7`**: the largest height of a ground term of a fixed binding. -/
noncomputable def monadicH : Nat :=
  (partnerKeys P R).sup (fixedHeight P)

/-- **`Δ_7 = η_7 (1 + δ + ⋯ + δ^{n_7})`**, for `δ` the largest number of positions on `R` of an
index. -/
noncomputable def monadicDelta : Nat :=
  monadicEta P R L * ∑ i ∈ Finset.range (monadicN P R + 1), maxPositionsOnR P R ^ i

end Printed

variable [DecidableEq ι] (idx : List ι)

/-- **`n_7`, computed** from the clauses of the indices in `idx`. -/
def monadicNOf : Nat :=
  4 * ((partnerKeysOf P R idx).map fun k => 3 ^ freeCount P k).sum

/-- **`η_7`, computed** from the clauses of the indices in `idx`. -/
def monadicEtaOf : Nat :=
  ((partnerKeysOf P R idx).map (levelSum P L)).foldr max 0

/-- **`h_7`, computed** from the clauses of the indices in `idx`. -/
def monadicHOf : Nat :=
  ((partnerKeysOf P R idx).map (fixedHeight P)).foldr max 0

/-- **`Δ_7`, computed** from the clauses of the indices in `idx`. -/
def monadicDeltaOf : Nat :=
  monadicEtaOf P R L idx *
    ∑ i ∈ Finset.range (monadicNOf P R idx + 1), maxPositionsOnROf P R idx ^ i

/-- **The bound of row 7**, computed from the clauses of the indices in `idx` and the letters `L`:
`h + h_7 + (h_7 + Δ_7) h_Φ`, with `h` the largest height of an argument on `R` (`heightBound`).
-/
def monadicBoundOf : Nat :=
  heightBound P R idx + monadicHOf P R idx +
    (monadicHOf P R idx + monadicDeltaOf P R L idx) * letterHeight L

variable {P R L idx} [Fintype ι]

/-- `n_7` is computed. -/
theorem monadicNOf_eq (hidx : ∀ j, j ∈ idx) : monadicNOf P R idx = monadicN P R := by
  rw [monadicNOf, monadicN, ← toFinset_partnerKeysOf hidx,
    List.sum_toFinset _ (nodup_partnerKeysOf P R idx)]

/-- `η_7` is computed. -/
theorem monadicEtaOf_eq (hidx : ∀ j, j ∈ idx) : monadicEtaOf P R L idx = monadicEta P R L := by
  rw [monadicEtaOf, monadicEta, foldr_max_map_eq_sup, toFinset_partnerKeysOf hidx]

/-- `h_7` is computed. -/
theorem monadicHOf_eq (hidx : ∀ j, j ∈ idx) : monadicHOf P R idx = monadicH P R := by
  rw [monadicHOf, monadicH, foldr_max_map_eq_sup, toFinset_partnerKeysOf hidx]

/-- `Δ_7` is computed. -/
theorem monadicDeltaOf_eq (hidx : ∀ j, j ∈ idx) :
    monadicDeltaOf P R L idx = monadicDelta P R L := by
  rw [monadicDeltaOf, monadicDelta, monadicEtaOf_eq hidx, monadicNOf_eq hidx,
    maxPositionsOnROf_eq hidx]

/-- **The bound of row 7 is the printed one** (Paper IV, Appendix A.6, row 7, *Heights*): when
`idx` lists every index, `monadicBoundOf` is `h + h_7 + (h_7 + Δ_7) h_Φ` with `h = hgt(P)` and
the printed parts, an equality of natural numbers, for the letters `L`. -/
theorem monadicBoundOf_eq (hidx : ∀ j, j ∈ idx) :
    monadicBoundOf P R L idx =
      hgt P R + monadicH P R + (monadicH P R + monadicDelta P R L) * letterHeight L := by
  rw [monadicBoundOf, heightBound_eq_hgt hidx, monadicHOf_eq hidx, monadicDeltaOf_eq hidx]

end Bound

/-! ## Profiles -/

/-- **The records of `n` link edges**: every list of `n` choices, each none or a direction. -/
def recordsOfLength : Nat → List (List (Option Bool))
  | 0 => [[]]
  | n + 1 => (recordsOfLength n).flatMap fun r => [none :: r, some false :: r, some true :: r]

/-- Each record extends to three records. -/
theorem length_flatMap_records : ∀ l : List (List (Option Bool)),
    (l.flatMap fun r => [none :: r, some false :: r, some true :: r]).length = 3 * l.length
  | [] => by simp
  | r :: l => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      length_flatMap_records l]
    omega

/-- There are `3^n` records of `n` link edges. -/
theorem length_recordsOfLength : ∀ n, (recordsOfLength n).length = 3 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [recordsOfLength, length_flatMap_records, length_recordsOfLength n, Nat.pow_succ,
      Nat.mul_comm]

/-- Every record is a record of its length. -/
theorem mem_recordsOfLength : ∀ r : List (Option Bool), r ∈ recordsOfLength r.length
  | [] => List.mem_singleton_self _
  | c :: r => by
    rw [List.length_cons, recordsOfLength]
    refine List.mem_flatMap.mpr ⟨r, mem_recordsOfLength r, ?_⟩
    match c with
    | none => simp
    | some false => simp
    | some true => simp

section Profiles

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R] [DecidableEq ι]
  (idx : List ι)

/-- **The profiles of row 7**, from the clauses of the indices in `idx`: a key of partners, a
record of its link edges, and at most one source and at most one sink. -/
def monadicProfilesOf : List ((ι × Nat × ι × Nat) × List (Option Bool) × Nat × Nat) :=
  (partnerKeysOf P R idx).flatMap fun k => (recordsOfLength (freeCount P k)).flatMap fun r =>
    [(k, r, 0, 0), (k, r, 0, 1), (k, r, 1, 0), (k, r, 1, 1)]

variable {P R idx}

omit [DecidableEq ι] in
/-- Each record of a key gives four profiles. -/
theorem length_flatMap_profiles (k : ι × Nat × ι × Nat) : ∀ l : List (List (Option Bool)),
    (l.flatMap fun r => [(k, r, 0, 0), (k, r, 0, 1), (k, r, 1, 0), (k, r, 1, 1)]).length =
      4 * l.length
  | [] => by simp
  | r :: l => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      length_flatMap_profiles k l]
    omega

/-- **There are `n_7` profiles**, as `monadicNOf` computes it. -/
theorem length_monadicProfilesOf : (monadicProfilesOf P R idx).length = monadicNOf P R idx := by
  unfold monadicProfilesOf monadicNOf
  generalize partnerKeysOf P R idx = l
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons,
      length_flatMap_profiles, length_recordsOfLength]
    ring

/-- **Every profile of a key of partners is listed**, when `idx` lists every index. -/
theorem mem_monadicProfilesOf (hidx : ∀ j, j ∈ idx) {k : ι × Nat × ι × Nat}
    {r : List (Option Bool)} {s₀ s₁ : Nat} (hk : PartnerKey P R k) (hr : r.length = freeCount P k)
    (h₀ : s₀ ≤ 1) (h₁ : s₁ ≤ 1) : (k, r, s₀, s₁) ∈ monadicProfilesOf P R idx := by
  refine List.mem_flatMap.mpr ⟨k, (mem_partnerKeysOf hidx).mpr hk,
    List.mem_flatMap.mpr ⟨r, hr ▸ mem_recordsOfLength r, ?_⟩⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₀ with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₁ with rfl | rfl <;> simp

end Profiles

end Matchings
end Contraction
