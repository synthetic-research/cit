import Mathlib.Data.Set.List
import TranscendentalSyntaxMathlib.Width.FlowAndRotationCount
import TranscendentalSyntaxMathlib.Width.RouteHeights
import TranscendentalSyntaxMathlib.Width.TwoClauses

/-!
# Two clauses suffice: the flows of the words of `Q`, and `UH`

Theorem 7.20 "Two clauses suffice" (RES-131) of Paper IV (Resources), Section 7.9 ("Two positions
per index"), part (3), with its proof (Appendix A.6). Let `P` be a one-symbol programme on `R`,
on the symbol `b` (`OneSymbol`), in which every negative position is a partner of every positive
one, let `e 0, …, e n` be its indices with positions on `R`, and let `Q := G + C_k` be the
programme of `Width/TwoClauses.lean` (`twoClauses`), with `k = n + 1`. Let `P` satisfy (H) on
`R`, so that `Q` does too.

* **`UH`** (`OneSymbol.uniformHeight_iff_twoClauses`): `P` satisfies `UH` on `R` exactly when
  `Q` does. Each of them satisfies `UH` exactly when the flows of its words are finitely many, up
  to renaming (`OneSymbol.uniformHeight_iff_words`, by Proposition 7.19 "Route flows" (1),
  RES-130).
* **The count** (`OneSymbol.twoClauses_count`, `wordFlowsNumber_twoClauseFlows`): if the flows of
  the words of `P` are `N` in number, up to renaming, those of `Q` are `N'` in number, with
  `N ≤ N' ≤ k(N + 1)^k`.
  * **At most `k(N + 1)^k`** (`coversWords_twoClauseFlows`): the permutation of the product form
    of a word of `Q` is the rotation `l ↦ l - c` (`exists_productForm_snd`), so a word of `Q`
    whose flow is defined realizes the relation of `c` and of the relations of its slots
    (`productRelation`), each the equality, for an empty word, or the instances of a member of a
    list that covers the flows of the words of `P` (`slotRelation`). These `k(N + 1)^k` relations
    give as many terms (`coversWords_of_relations`).
  * **At least `N`** (`coversWords_of_twoClauseFlows`): a word of `P` is the first slot of a word
    of `Q` that keeps each slot in place (`exists_word_productForm`), whose flow is defined, as
    those of the words of `P` are. Words of `P` whose words of `Q` have renamed flows have
    renamed flows, as their pairs are those of the first slot.

Readings.

* **The words of `P`.** The words of `P` are read over the slots, as the words of the flows
  `fun l => E (e l)`. As `e` lists the indices with positions, a list covers the flows of the
  words of `P` over these indices, up to renaming, exactly when it covers those of these words
  (`coversWords_comp_iff`).
* **Counting by covering lists.** "The flows are `N` in number, up to renaming" is read as
  `WordFlowsNumber` (`Width/FlowAndRotationCount.lean`), as for Lemma 7.22 "Shared values"(3):
  `N` is the least length of a list that covers them, up to renaming. A covering list of that
  length has one term for each class of flows under renaming (`WordFlowsNumber.representatives`),
  and `N` is the least length exactly when some list of `N` flows of words, up to renaming, no two
  of them renamings of each other, covers them (`wordFlowsNumber_iff_representatives`).
* **(H) in the count.** The upper bound needs neither (H) nor the partners. The lower bound holds
  whenever the words of `P` relate some pair (`hdef`), which (H) gives. That hypothesis contains
  the partner condition, as a word of two letters that relates some pair is a route
  (`isRoute_of_realizes`), its first letter a partner of its second; only the upper bound is free
  of the partners.
* **Routes.** The paper reads `UH` off the flows of the words because, under (H), the closed
  routes are the words and the words read backwards. Here `UH` is read off the flows of the
  routes (`OneSymbol.route_flows_cover_of_height`, `OneSymbol.uniformHeight_iff`), and a word
  whose flow is defined is a route (`isRoute_of_realizes`).

Uses, from the core: `Clause`; `Term` with `var` and `pair`; `ResourcePath.Path.realizes`;
`GroundBasis.Instance` and `GroundBasis.Variant`. From this package: `Width/RouteFlows.lean`
(`OneSymbol` with the field `mem`, `HasPosition`, `hasPosition_flowsOn`),
`Width/RouteHeights.lean` (`OneSymbol.route_flows_cover_of_height`,
`OneSymbol.uniformHeight_iff`), `Width/Matchings.lean` (`SatisfiesH`, `UniformHeight`),
`Width/ProgrammeWords.lean` (`pathOfWord`, `Partners`, `isRoute_of_realizes`, `CoversWords`),
`Width/RouteRelations.lean` (`wordPairs`), `Width/SharedValues.lean` (`FlowOf`,
`realizes_of_flowOf`, `exists_flowOf_of_realizes`), `Width/DisjointProducts.lean`
(`instance_iff_of_variant`), `Width/DisjointFlows.lean` (`variant_trans`, `variant_symm`),
`Width/ShiftGradedPaths.lean` (`instance_left`),
`Width/FlowAndRotationCount.lean` (`coversWords_of_relations`, `WordFlowsNumber`),
`Width/SlotProducts.lean` (`slotTuple`, `slotTuple_injective`, `exists_slotTuple_of_instance`)
and `Width/TwoClauses.lean` (`twoClauseFlows`, `twoClauses`, `productForm`, `wordPairs_cons`,
`wordPairs_twoClauseFlows_iff`, `mem_productForm`, `exists_word_productForm`,
`OneSymbol.twoClauses_one`, `OneSymbol.satisfiesH_iff_twoClauses`,
`OneSymbol.exists_wordPairs_self`). From Mathlib: `Set.range` with `range_list_map`;
`Finset.univ`, `Finset.toList` with `length_toList` and `mem_toList`, `Finset.mem_univ`,
`Finset.card_univ`; `Fintype.card_prod`, `Fintype.card_fun`, `Fintype.card_option`,
`Fintype.card_fin`, `Fintype.card_le_of_injective`; `Function.Injective`; `Function.update` with
`update_self` and `update_of_ne`; `Nat.find` with `find_spec` and `find_min'`; `sub_zero`,
`sub_sub`, `le_of_eq`, `lt_or_gt_of_ne`. From Lean's library, besides the rules of equality and
of the connectives: `List.map` with `map_map`, `mem_map`, `mem_map_of_mem` and `length_map`;
`List.get` with `mem_iff_get` and `get_mem`;
`List.getElem_of_mem`; `List.eraseIdx` with `mem_eraseIdx_iff_getElem` and
`length_eraseIdx_of_lt`; `List.Pairwise` with `pairwise_iff_getElem`; `List.mem_cons_self`,
`List.mem_cons_of_mem`, `List.cons_ne_nil`, `List.exists_cons_of_ne_nil`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction GroundBasis GradedFlows

universe u v w
variable {ι : Type u} {Symbol : Type v}

/-! ## The words of `P`, read over the slots -/

/-- The path of a word of the flows `fun l => E (e l)` is that of the word of `E` of the values
of its letters. -/
theorem pathOfWord_comp {κ : Type w} (E : ι → Term Symbol × Term Symbol) (e : κ → ι) (l : κ)
    (ls : List κ) : pathOfWord (fun l => E (e l)) l ls = pathOfWord E (e l) (ls.map e) := by
  rw [pathOfWord, pathOfWord, List.map_map]
  rfl

/-- **The words of `P` over its indices with positions, read over the slots**: when `e` lists the
indices in `Pos`, a list covers the flows of the words of `E` over the indices in `Pos`, up to
renaming, exactly when it covers those of the words of `fun l => E (e l)`. -/
theorem coversWords_comp_iff {κ : Type w} {E : ι → Term Symbol × Term Symbol} {Pos : ι → Prop}
    (e : κ → ι) (he : ∀ i, Pos i ↔ ∃ l, e l = i) (M : List (Term Symbol)) :
    CoversWords (fun l => E (e l)) M ↔
      ∀ j js, Pos j → (∀ j' ∈ js, Pos j') → ∀ a a', FlowOf (pathOfWord E j js) a a' →
        ∃ G ∈ M, Variant (.pair a a') G := by
  constructor
  · intro hM j js hj hjs a a' hf
    obtain ⟨l, rfl⟩ := (he j).mp hj
    obtain ⟨ls, rfl⟩ : js ∈ Set.range (List.map e) := by
      rw [Set.range_list_map]
      exact fun j' hj' => (he j').mp (hjs j' hj')
    rw [← pathOfWord_comp] at hf
    exact hM l ls a a' hf
  · intro hM l ls a a' hf
    rw [pathOfWord_comp] at hf
    refine hM (e l) (ls.map e) ((he _).mpr ⟨l, rfl⟩) (fun j' hj' => ?_) a a' hf
    obtain ⟨l', -, rfl⟩ := List.mem_map.mp hj'
    exact (he _).mpr ⟨l', rfl⟩

/-- **`UH` from the flows of the words**, from Proposition 7.19 "Route flows" (1) (RES-130), as in
the proof of Theorem 7.20(3), Appendix A.6: a one-symbol programme with finitely many indices
that satisfies (H) on `R` has uniform height on `R` exactly when the flows of its words over its
indices with positions are finitely many, up to renaming. -/
theorem OneSymbol.uniformHeight_iff_words [Fintype ι] {P : ι → Clause Symbol} {R : Symbol → Prop}
    {b : Symbol} {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt) (hH : SatisfiesH P R) :
    UniformHeight P R ↔ ∃ M : List (Term Symbol), ∀ j js, HasPosition P R j →
      (∀ j' ∈ js, HasPosition P R j') → ∀ a a', FlowOf (pathOfWord E j js) a a' →
        ∃ G ∈ M, Variant (.pair a a') G := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨M, hM⟩ := hP.route_flows_cover_of_height hd
    exact ⟨M, fun j js hj hjs a a' hf => hM j js hj hjs
      (isRoute_of_realizes E j js a a' (realizes_of_flowOf hf)) a a' hf⟩
  · rintro ⟨M, hM⟩
    exact (hP.uniformHeight_iff hH).mpr ⟨M, fun j js hj hjs _ a a' hf => hM j js hj hjs a a' hf⟩

variable {E : ι → Term Symbol × Term Symbol} {n : Nat}

/-! ## The words of `Q` -/

/-- **The permutation of a product form is a rotation**: `σ l = l - c`, where `c` is the number
of the letters `C_k` of the word, modulo `k = n + 1`. -/
theorem exists_productForm_snd (e : Fin (n + 1) → ι) :
    ∀ w : List Bool, ∃ c : Fin (n + 1), ∀ l, (productForm e w).2 l = l - c
  | [] => ⟨0, fun l => (sub_zero l).symm⟩
  | true :: w => exists_productForm_snd e w
  | false :: w => by
    obtain ⟨c, hc⟩ := exists_productForm_snd e w
    exact ⟨1 + c, fun l => (hc (l - 1)).trans (sub_sub l 1 c)⟩

/-- **A word of `Q` relates tuples only**: a nonempty word relates the tuple of the `x l` to the
tuple of the `y l` exactly when each `x l` is related to `y (σ l)` by the word `S l` of `P`, where
`(S, σ)` is its product form. -/
theorem wordPairs_twoClauseFlows_cons_iff (e : Fin (n + 1) → ι) (c : Bool) (cs : List Bool)
    (X Y : Term Symbol) :
    wordPairs (twoClauseFlows E e) (c :: cs) X Y ↔
      ∃ x y : Fin (n + 1) → Term Symbol, X = slotTuple x ∧ Y = slotTuple y ∧
        ∀ l, wordPairs E ((productForm e (c :: cs)).1 l) (x l)
          (y ((productForm e (c :: cs)).2 l)) := by
  constructor
  · intro h
    obtain ⟨Z, hZ, -⟩ := (wordPairs_cons (twoClauseFlows E e) c cs X Y).mp h
    obtain ⟨x, rfl⟩ : ∃ x : Fin (n + 1) → Term Symbol, X = slotTuple x := by
      cases c <;> exact exists_slotTuple_of_instance (instance_left hZ)
    obtain ⟨y, rfl, hy⟩ := (wordPairs_twoClauseFlows_iff e (c :: cs) x Y).mp h
    exact ⟨x, y, rfl, rfl, hy⟩
  · rintro ⟨x, y, rfl, rfl, h⟩
    exact (wordPairs_twoClauseFlows_iff e (c :: cs) x _).mpr ⟨y, rfl, h⟩

/-- The words of the product form of a word of `Q`, when not empty, are words of the flows
`fun l => E (e l)`, read over the slots. -/
theorem exists_productForm_eq (e : Fin (n + 1) → ι) (w : List Bool) (l : Fin (n + 1)) {j : ι}
    {js : List ι} (h : (productForm e w).1 l = j :: js) :
    ∃ (l₀ : Fin (n + 1)) (ls : List (Fin (n + 1))), (productForm e w).1 l = (l₀ :: ls).map e := by
  obtain ⟨l₀, rfl⟩ := mem_productForm e w l j (by rw [h]; exact List.mem_cons_self)
  obtain ⟨ls, rfl⟩ : js ∈ Set.range (List.map e) := by
    rw [Set.range_list_map]
    exact fun i hi => mem_productForm e w l i (by rw [h]; exact List.mem_cons_of_mem _ hi)
  exact ⟨l₀, ls, h⟩

/-! ## At most `k(N + 1)^k` -/

/-- The relation of a slot: the equality for `none`, an empty word, and for `some i` the
instances of the `i`-th member of `M`. -/
def slotRelation (M : List (Term Symbol)) :
    Option (Fin M.length) → Term Symbol → Term Symbol → Prop
  | none => fun x y => x = y
  | some i => fun x y => Instance (.pair x y) (M.get i)

/-- The relation of the rotation `c` and of the relations `o l` of the slots: the pairs of tuples
whose slot `l` is related by the relation of `o l` to the slot `l - c`. -/
def productRelation {n : Nat} (M : List (Term Symbol))
    (d : Fin (n + 1) × (Fin (n + 1) → Option (Fin M.length))) (X Y : Term Symbol) : Prop :=
  ∃ x y : Fin (n + 1) → Term Symbol, X = slotTuple x ∧ Y = slotTuple y ∧
    ∀ l, slotRelation M (d.2 l) (x l) (y (l - d.1))

/-- **At most `k(N + 1)^k`** (Paper IV, Theorem 7.20(3), and its proof in Appendix A.6): when `M`
covers the flows of the words of `P`, read over the slots, up to renaming, a list of
`k(|M| + 1)^k` terms covers those of `Q`, here with `k = n + 1`. A word of `Q` whose flow is
defined realizes the relation of its rotation and of the relations of its slots, each the
equality or the instances of a member of `M`. -/
theorem coversWords_twoClauseFlows (e : Fin (n + 1) → ι) {M : List (Term Symbol)}
    (hM : CoversWords (fun l => E (e l)) M) :
    ∃ M' : List (Term Symbol), M'.length = (n + 1) * (M.length + 1) ^ (n + 1) ∧
      CoversWords (twoClauseFlows E e) M' := by
  have hL : ((Finset.univ : Finset (Fin (n + 1) × (Fin (n + 1) → Option (Fin M.length)))).toList.map
      (productRelation M)).length = (n + 1) * (M.length + 1) ^ (n + 1) := by
    simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  rw [← hL]
  refine coversWords_of_relations _ fun c cs a a' hf => ?_
  obtain ⟨c₀, hc₀⟩ := exists_productForm_snd e (c :: cs)
  obtain ⟨x, y, -, -, hxy⟩ :=
    (wordPairs_twoClauseFlows_cons_iff e c cs a a').mp (realizes_of_flowOf hf)
  have hslot : ∀ l, ∃ o : Option (Fin M.length), ∀ x' y',
      wordPairs E ((productForm e (c :: cs)).1 l) x' y' ↔ slotRelation M o x' y' := by
    intro l
    cases hS : (productForm e (c :: cs)).1 l with
    | nil => exact ⟨none, fun _ _ => Iff.rfl⟩
    | cons j js =>
      obtain ⟨l₀, ls, hls⟩ := exists_productForm_eq e (c :: cs) l hS
      have hr := hxy l
      rw [hls] at hr
      obtain ⟨b₁, b₂, hb⟩ := exists_flowOf_of_realizes hr
      rw [← pathOfWord_comp] at hb
      obtain ⟨G, hG, hv⟩ := hM l₀ ls b₁ b₂ hb
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hG
      refine ⟨some i, fun x' y' => ?_⟩
      rw [← hS, hls]
      show (pathOfWord E (e l₀) (ls.map e)).realizes x' y' ↔ _
      rw [← pathOfWord_comp]
      exact (hb x' y').symm.trans (instance_iff_of_variant hv)
  choose o ho using hslot
  refine ⟨productRelation M (c₀, o),
    List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _)), fun X Y => ?_⟩
  show wordPairs (twoClauseFlows E e) (c :: cs) X Y ↔ _
  rw [wordPairs_twoClauseFlows_cons_iff]
  refine exists_congr fun x => exists_congr fun y => and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun l => ?_))
  rw [← hc₀ l]
  exact ho l (x l) _

/-! ## At least `N` -/

/-- Every word of the product form of a word of `Q` relates some pair, when every word of `P`,
read over the slots, does. -/
theorem exists_wordPairs_productForm (e : Fin (n + 1) → ι)
    (hdef : ∀ l ls, ∃ x y, (pathOfWord (fun l => E (e l)) l ls).realizes x y) (w : List Bool)
    (l : Fin (n + 1)) : ∃ x y, wordPairs E ((productForm e w).1 l) x y := by
  cases hS : (productForm e w).1 l with
  | nil => exact ⟨.var 0, .var 0, rfl⟩
  | cons j js =>
    obtain ⟨l₀, ls, hls⟩ := exists_productForm_eq e w l hS
    obtain ⟨x, y, h⟩ := hdef l₀ ls
    rw [pathOfWord_comp] at h
    refine ⟨x, y, ?_⟩
    rw [← hS, hls]
    exact h

/-- **At least `N`** (Paper IV, Theorem 7.20(3), and its proof in Appendix A.6): when every word
of `P`, read over the slots, relates some pair, a list that covers the flows of the words of `Q`,
up to renaming, gives one as long that covers those of `P`. The flow of a word of `P` is read off
the first slot of the flow of a word of `Q` that keeps each slot in place
(`exists_word_productForm`), and words of `P` whose words of `Q` have renamed flows have renamed
flows. -/
theorem coversWords_of_twoClauseFlows (e : Fin (n + 1) → ι)
    (hdef : ∀ l ls, ∃ x y, (pathOfWord (fun l => E (e l)) l ls).realizes x y)
    {M' : List (Term Symbol)} (hM' : CoversWords (twoClauseFlows E e) M') :
    ∃ M : List (Term Symbol), M.length = M'.length ∧ CoversWords (fun l => E (e l)) M := by
  classical
  let R : Term Symbol → Term Symbol → Term Symbol → Prop := fun G' x y =>
    ∃ (l : Fin (n + 1)) (ls : List (Fin (n + 1))) (c : Bool) (cs : List Bool) (f f' : Term Symbol),
      (productForm e (c :: cs)).1 0 = (l :: ls).map e ∧
        (∀ l', (productForm e (c :: cs)).2 l' = l') ∧
          FlowOf (pathOfWord (twoClauseFlows E e) c cs) f f' ∧ Variant (.pair f f') G' ∧
            (pathOfWord (fun l => E (e l)) l ls).realizes x y
  rw [← List.length_map (f := R)]
  refine coversWords_of_relations _ fun l ls a a' ha => ?_
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_word_productForm e ((l :: ls).map e) fun i hi => by
    obtain ⟨l', -, rfl⟩ := List.mem_map.mp hi
    exact ⟨l', rfl⟩
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (hw (List.cons_ne_nil _ _))
  choose px py hp using exists_wordPairs_productForm e hdef (c :: cs)
  have hQ : wordPairs (twoClauseFlows E e) (c :: cs) (slotTuple px) (slotTuple py) :=
    (wordPairs_twoClauseFlows_cons_iff e c cs _ _).mpr
      ⟨px, py, rfl, rfl, fun l' => by rw [hw₂ l']; exact hp l'⟩
  obtain ⟨f, f', hf⟩ := exists_flowOf_of_realizes hQ
  obtain ⟨G', hG', hv⟩ := hM' c cs f f' hf
  refine ⟨R G', List.mem_map_of_mem hG',
    fun x y => ⟨fun h => ⟨l, ls, c, cs, f, f', hw₁, hw₂, hf, hv, h⟩, ?_⟩⟩
  rintro ⟨l₂, ls₂, c₂, cs₂, f₂, f₂', hw₁₂, hw₂₂, hf₂, hv₂, h₂⟩
  choose qx qy hq using exists_wordPairs_productForm e hdef (c₂ :: cs₂)
  have h₂' : wordPairs E ((productForm e (c₂ :: cs₂)).1 0) x y := by
    rw [hw₁₂]
    show (pathOfWord E (e l₂) (ls₂.map e)).realizes x y
    rw [← pathOfWord_comp]
    exact h₂
  have hQ₂ : wordPairs (twoClauseFlows E e) (c₂ :: cs₂) (slotTuple (Function.update qx 0 x))
      (slotTuple (Function.update qy 0 y)) :=
    (wordPairs_twoClauseFlows_cons_iff e c₂ cs₂ _ _).mpr ⟨_, _, rfl, rfl, fun l' => by
      rw [hw₂₂ l']
      by_cases hl : l' = 0
      · subst hl
        rw [Function.update_self, Function.update_self]
        exact h₂'
      · rw [Function.update_of_ne hl, Function.update_of_ne hl]
        exact hq l'⟩
  have hQ₁ : wordPairs (twoClauseFlows E e) (c :: cs) (slotTuple (Function.update qx 0 x))
      (slotTuple (Function.update qy 0 y)) :=
    (hf _ _).mp ((instance_iff_of_variant (variant_trans hv (variant_symm hv₂))).mpr
      ((hf₂ _ _).mpr hQ₂))
  obtain ⟨x₁, y₁, hx₁, hy₁, h₁⟩ := (wordPairs_twoClauseFlows_cons_iff e c cs _ _).mp hQ₁
  obtain rfl := slotTuple_injective hx₁
  obtain rfl := slotTuple_injective hy₁
  have h₀ := h₁ 0
  rw [hw₁, hw₂ 0, Function.update_self, Function.update_self] at h₀
  rw [pathOfWord_comp]
  exact h₀

/-! ## A least covering list -/

/-- **A least covering list has one term for each flow, up to renaming**: when the flows of the
words of `E` are `N` in number, up to renaming, a list of `N` terms that covers them has each of
its terms a renaming of the flow of a word, and no two of its terms are renamings of each other.
So `N` is the number of the classes of these flows under renaming. -/
theorem WordFlowsNumber.representatives {κ : Type w} {E : κ → Term Symbol × Term Symbol}
    {N : Nat} (hN : WordFlowsNumber E N) {M : List (Term Symbol)} (hM : CoversWords E M)
    (hlen : M.length = N) :
    (∀ G ∈ M, ∃ j js a a', FlowOf (pathOfWord E j js) a a' ∧ Variant (.pair a a') G) ∧
      M.Pairwise fun G G' => ¬ Variant G G' := by
  constructor
  · intro G hG
    by_contra hno
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hG
    have hcov : CoversWords E (M.eraseIdx i) := by
      intro j js a a' hf
      obtain ⟨G', hG', hv⟩ := hM j js a a' hf
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hG'
      refine ⟨M[k], List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, fun hki => ?_, rfl⟩, hv⟩
      subst hki
      exact hno ⟨j, js, a, a', hf, hv⟩
    have hle := hN.2 _ hcov
    rw [List.length_eraseIdx_of_lt hi] at hle
    omega
  · rw [List.pairwise_iff_getElem]
    intro i k hi hk hik hv
    have hcov : CoversWords E (M.eraseIdx k) := by
      intro j js a a' hf
      obtain ⟨G', hG', hv'⟩ := hM j js a a' hf
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hG'
      by_cases hmk : m = k
      · subst hmk
        exact ⟨M[i], List.mem_eraseIdx_iff_getElem.mpr ⟨i, hi, by omega, rfl⟩,
          variant_trans hv' (variant_symm hv)⟩
      · exact ⟨M[m], List.mem_eraseIdx_iff_getElem.mpr ⟨m, hm, hmk, rfl⟩, hv'⟩
    have hle := hN.2 _ hcov
    rw [List.length_eraseIdx_of_lt hk] at hle
    omega

/-- **The count by representatives**: the flows of the words of `E` are `N` in number, up to
renaming (`WordFlowsNumber`), exactly when some list of `N` terms, each a renaming of the flow of
a word and no two of them renamings of each other, covers these flows, up to renaming. -/
theorem wordFlowsNumber_iff_representatives {κ : Type w} {E : κ → Term Symbol × Term Symbol}
    {N : Nat} :
    WordFlowsNumber E N ↔ ∃ M : List (Term Symbol), M.length = N ∧ CoversWords E M ∧
      (∀ G ∈ M, ∃ j js a a', FlowOf (pathOfWord E j js) a a' ∧ Variant (.pair a a') G) ∧
        M.Pairwise fun G G' => ¬ Variant G G' := by
  constructor
  · intro hN
    obtain ⟨M, hlen, hM⟩ := hN.1
    exact ⟨M, hlen, hM, hN.representatives hM hlen⟩
  · rintro ⟨M, rfl, hM, hrep, hpw⟩
    refine ⟨⟨M, rfl, hM⟩, fun M' hM' => ?_⟩
    have hcov : ∀ i : Fin M.length, ∃ k : Fin M'.length, Variant (M.get i) (M'.get k) := by
      intro i
      obtain ⟨j, js, a, a', hf, hv⟩ := hrep _ (List.get_mem M i)
      obtain ⟨G', hG', hv'⟩ := hM' j js a a' hf
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hG'
      exact ⟨k, variant_trans (variant_symm hv) hv'⟩
    choose g hg using hcov
    have hinj : Function.Injective g := by
      intro i i' hii'
      by_contra hne
      have h' := hg i'
      rw [← hii'] at h'
      have hv := variant_trans (hg i) (variant_symm h')
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hpw i i' i.2 i'.2 hlt hv
      · exact List.pairwise_iff_getElem.mp hpw i' i i'.2 i.2 hlt (variant_symm hv)
    have hle := Fintype.card_le_of_injective g hinj
    rwa [Fintype.card_fin, Fintype.card_fin] at hle

/-! ## Theorem 7.20(3) -/

/-- **Theorem 7.20 "Two clauses suffice" (3), the count** (RES-131) of Paper IV (Resources),
Section 7.9: when every word of `P`, read over the slots, relates some pair, and the flows of
these words are `N` in number, up to renaming, those of `Q` are `N'` in number, with
`N ≤ N' ≤ k(N + 1)^k`, here with `k = n + 1`. -/
theorem wordFlowsNumber_twoClauseFlows (e : Fin (n + 1) → ι)
    (hdef : ∀ l ls, ∃ x y, (pathOfWord (fun l => E (e l)) l ls).realizes x y) {N : Nat}
    (hN : WordFlowsNumber (fun l => E (e l)) N) :
    ∃ N', WordFlowsNumber (twoClauseFlows E e) N' ∧ N ≤ N' ∧
      N' ≤ (n + 1) * (N + 1) ^ (n + 1) := by
  classical
  obtain ⟨⟨M, hMlen, hM⟩, hNmin⟩ := hN
  obtain ⟨M', hM'len, hM'⟩ := coversWords_twoClauseFlows e hM
  have hex : ∃ N', ∃ M'' : List (Term Symbol), M''.length = N' ∧
      CoversWords (twoClauseFlows E e) M'' := ⟨_, M', rfl, hM'⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun M'' h => Nat.find_min' hex ⟨M'', rfl, h⟩⟩, ?_, ?_⟩
  · obtain ⟨M'', hlen, hcov⟩ := Nat.find_spec hex
    obtain ⟨M₀, hM₀len, hM₀⟩ := coversWords_of_twoClauseFlows e hdef hcov
    exact (hNmin M₀ hM₀).trans (hM₀len.trans hlen).le
  · refine (Nat.find_min' hex ⟨M', rfl, hM'⟩).trans (le_of_eq ?_)
    rw [hM'len, hMlen]

variable {R : Symbol → Prop} {b : Symbol} {e : Fin (n + 1) → ι}

/-- Under (H), every word of `P` over its indices with positions, read over the slots, relates
some pair: it relates some value to itself (`OneSymbol.exists_wordPairs_self`, by
Proposition 7.19 "Route flows" (3), RES-130). -/
theorem OneSymbol.exists_realizes_of_satisfiesH {P : ι → Clause Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt)
    (hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i')
    (he : ∀ i, HasPosition P R i ↔ ∃ l, e l = i) (hH : SatisfiesH P R) (l : Fin (n + 1))
    (ls : List (Fin (n + 1))) : ∃ x y, (pathOfWord (fun l => E (e l)) l ls).realizes x y := by
  obtain ⟨z, hz⟩ := hP.exists_wordPairs_self hpart hH ((l :: ls).map e) fun i hi => by
    obtain ⟨l', -, rfl⟩ := List.mem_map.mp hi
    exact (he _).mpr ⟨l', rfl⟩
  rw [pathOfWord_comp]
  exact ⟨z, z, hz⟩

/-- **Theorem 7.20 "Two clauses suffice" (3)** (RES-131) of Paper IV (Resources), Section 7.9:
if `P` satisfies (H) on `R`, and so `Q` does, `P` satisfies `UH` on `R` exactly when `Q` does. -/
theorem OneSymbol.uniformHeight_iff_twoClauses [Fintype ι] {P : ι → Clause Symbol}
    {negAt posAt : ι → Nat} (hP : OneSymbol P R b E negAt posAt)
    (hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i')
    (he : ∀ i, HasPosition P R i ↔ ∃ l, e l = i) (hH : SatisfiesH P R) :
    UniformHeight P R ↔ UniformHeight (twoClauses b E e) R := by
  obtain ⟨hQ, -, -⟩ := hP.twoClauses_one hpart he
  rw [hP.uniformHeight_iff_words hH,
    hQ.uniformHeight_iff_words ((hP.satisfiesH_iff_twoClauses hpart he).mp hH)]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨M', -, hM'⟩ := coversWords_twoClauseFlows e ((coversWords_comp_iff e he M).mpr hM)
    exact ⟨M', fun c cs _ _ a a' hf => hM' c cs a a' hf⟩
  · rintro ⟨M', hM'⟩
    obtain ⟨M, -, hM⟩ := coversWords_of_twoClauseFlows e
      (hP.exists_realizes_of_satisfiesH hpart he hH) fun c cs a a' hf =>
        hM' c cs (hasPosition_flowsOn hP.mem _ c) (fun c' _ => hasPosition_flowsOn hP.mem _ c')
          a a' hf
    exact ⟨M, (coversWords_comp_iff e he M).mp hM⟩

/-- **Theorem 7.20 "Two clauses suffice" (3), the count, under (H)** (RES-131): if `P` satisfies
(H) on `R` and the flows of its words over its indices with positions, read over the slots, are
`N` in number, up to renaming, those of `Q` are `N'` in number, with `N ≤ N' ≤ k(N + 1)^k`. -/
theorem OneSymbol.twoClauses_count {P : ι → Clause Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt)
    (hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i')
    (he : ∀ i, HasPosition P R i ↔ ∃ l, e l = i) (hH : SatisfiesH P R) {N : Nat}
    (hN : WordFlowsNumber (fun l => E (e l)) N) :
    ∃ N', WordFlowsNumber (twoClauseFlows E e) N' ∧ N ≤ N' ∧
      N' ≤ (n + 1) * (N + 1) ^ (n + 1) :=
  wordFlowsNumber_twoClauseFlows e (hP.exists_realizes_of_satisfiesH hpart he hH) hN

end Matchings
end Contraction
