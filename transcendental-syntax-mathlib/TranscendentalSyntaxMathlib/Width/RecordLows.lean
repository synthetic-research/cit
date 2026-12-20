import TranscendentalSyntaxMathlib.Width.RoutePowers
import TranscendentalSyntaxMathlib.Width.ShiftGradedPaths
import TranscendentalSyntaxMathlib.Width.WordStates

/-!
# Record lows

The paragraphs "Record lows" and (1) of the proof of Theorem "Shift-graded clauses" (RES-139,
being placed in Paper IV (Resources) Section 7.9, "Two positions per index"), for flows `E j`
given by a function on indices, as the flows of the indices with a position on `R` of a
one-symbol programme are. The setting (`GradedLetters`): the flows of the indices with a position
are shift-graded with the shifts `k`, of size at most `c`, with arguments of height at most `h`
over the symbols `S`, and every closed route of such indices whose relation relates something
closes. Under (H) every closed route closes (`OneSymbol.satisfiesH_iff_routes`); part (2) of
the theorem assumes it of the routes whose flows are defined.

* **Two record lows in one state** (`false_of_same_state`): if a route `u v` relates something,
  is not a rectangle, has the state of `u`, and the shifts along `v` add up to less than `0`,
  then the closed route `v` closes, every `u v^n` has the state of `u` (`rightPairs_relComp_congr`,
  `Width/WordStates.lean`), so the flows of the powers of `v` are not disjoint and have the
  shifts `n` times that of `v`, and their left arguments have unbounded height, against
  Proposition "Route flows"(2) (RES-130, being placed in Paper IV Section 7.9;
  `powers_height_le`).
* **Record lows** (`recordLows`, `le_of_recordLows`): a sequence that starts at `0` and falls by
  at most `c` at each step stays above `-c` times the number of its record lows.
* **The record lows of a word** (`shift_ge_of_cover`): in a route that relates something and is
  not a rectangle (its flow is not disjoint), at each record low the right argument of the flow
  of the first indices has height at most `h`, by Lemma "Shift-graded products"(3) (RES-138,
  being placed in Paper IV Section 7.9; `right_height_le_of_flowOf`), so their state is a state
  triple; distinct record lows have distinct entries in any cover `L` of the state triples, so
  the shifts along the route add up to at least `-c |L|`.
* **The bound** (`left_height_le_of_cover`, `right_height_le_of_cover`,
  `flow_heights_le_of_cover`): both arguments of the flow of every route of indices with a
  position have height at most `h + c |L|`. The left bound is Lemma "Shift-graded products"(2)
  (`left_height_le_of_flowOf`) with the bound on the first parts that are not rectangles; the
  right bound is the left bound for the flows with their arguments exchanged (`swapLetters`,
  `GradedLetters.swap`), whose routes are the routes read backwards (`wordPairs_swap_reverse`).

Uses, from the core: `ResourcePath.Path`, `allRules`; `GroundBasis.Instance`;
`ResourceAlphabet.Over`; `ProtectedFork.height`; `Term.subst_pair`. From Mathlib:
`Finset.card_le_card_of_injOn`, `List.isChain_append`, `List.isChain_reverse`. From this
package: `Width/WordStates.lean` (`rightPairs`, `Full`, `rectangle_iff_full`,
`disjoint_iff_of_flowOf`, `rightPairs_relComp_congr`, `sharedPairs`, `rightPairs_eq_sharedPairs`,
`sharedPairs_eq`, `over_of_flowOf_rules`, `StateCover`), `Width/ShiftGradedPaths.lean`
(`shiftGraded_of_flowOf`, `right_height_le_of_flowOf`, `left_height_le_of_flowOf`,
`pathOfWord_split`, `shiftSum_pathOfWord`), `Width/ShiftGradedFlows.lean` (`ShiftGraded`,
`ShiftGraded.swap`, `exists_common_of_not_disjoint`, `exists_placeAt`, `placeAt_le`,
`leftHeight_le_maxHeight`, `rightHeight_le_maxHeight`, `maxHeight_le_of_allRules`,
`shiftSum_appendPath`), `Width/RoutePowers.lean` (`powerTail`, `powers_height_le`),
`Width/ClosingRotation.lean` (`flowCloses_iff`), `Width/RouteRelations.lean` (`wordPairs`,
`wordPairs_append`), `Width/ProgrammeWords.lean` (`Partners`, `pathOfWord`),
`Width/DisjointFlows.lean` (`Rectangle`, `Rectangle.comp_left`, `Rectangle.comp_right`,
`realizes_appendPath`) and `Width/SharedValues.lean` (`FlowOf`, `realizes_of_flowOf`,
`exists_flowOf_of_realizes`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath GroundBasis ProtectedFork ResourceAlphabet

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Words -/

theorem allRules_pathOfWord {Q : Term Symbol → Term Symbol → Prop}
    (E : ι → Term Symbol × Term Symbol) :
    ∀ (j : ι) (js : List ι), (∀ i ∈ j :: js, Q (E i).1 (E i).2) → (pathOfWord E j js).allRules Q
  | j, [], h => h j List.mem_cons_self
  | j, j' :: js, h => by
    change Q (E j).1 (E j).2 ∧ (pathOfWord E j' js).allRules Q
    exact ⟨h j List.mem_cons_self,
      allRules_pathOfWord E j' js fun i hi => h i (List.mem_cons_of_mem _ hi)⟩

theorem exists_left_of_append {E : ι → Term Symbol × Term Symbol} {l l' : List ι}
    (h : ∃ x y, wordPairs E (l ++ l') x y) : ∃ x y, wordPairs E l x y := by
  obtain ⟨x, y, hxy⟩ := h
  rw [wordPairs_append] at hxy
  obtain ⟨z, hz, -⟩ := hxy
  exact ⟨x, z, hz⟩

theorem not_rectangle_left_of_append {E : ι → Term Symbol × Term Symbol} {l l' : List ι}
    (h : ¬ Rectangle (wordPairs E (l ++ l'))) : ¬ Rectangle (wordPairs E l) := by
  intro hl
  apply h
  rw [wordPairs_append]
  exact Rectangle.comp_right hl

/-- For a word whose relation relates something, being a rectangle is having full right pairs. -/
theorem rectangle_iff_full_of_word (E : ι → Term Symbol × Term Symbol) {w : List ι}
    (hw : w ≠ []) (hdef : ∃ x y, wordPairs E w x y) :
    Rectangle (wordPairs E w) ↔ Full (rightPairs (wordPairs E w)) := by
  obtain ⟨j, js, rfl⟩ := List.exists_cons_of_ne_nil hw
  obtain ⟨x, y, hxy⟩ := hdef
  obtain ⟨a, b, hf⟩ := exists_flowOf_of_realizes hxy
  exact rectangle_iff_full hf

theorem mem_of_mem_powerTail {j i : ι} {js : List ι} :
    ∀ n, i ∈ powerTail j js n → i ∈ j :: js
  | 0, h => List.mem_cons_of_mem _ h
  | n + 1, h => by
    change i ∈ js ++ j :: powerTail j js n at h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact mem_of_mem_powerTail n h

theorem sum_powerTail (f : ι → Int) (j : ι) (js : List ι) :
    ∀ n : Nat, ((j :: powerTail j js n).map f).sum = ((n : Int) + 1) * ((j :: js).map f).sum
  | 0 => by simp [powerTail]
  | n + 1 => by
    have e : j :: powerTail j js (n + 1) = (j :: js) ++ (j :: powerTail j js n) := by
      simp [powerTail]
    rw [e, List.map_append, List.sum_append, sum_powerTail f j js n]
    push_cast
    rw [Int.add_mul ((n : Int) + 1) 1, Int.one_mul]
    omega

/-! ## The setting -/

/-- **The setting of the record lows**: the flows `E j` of the indices `j` with a position are
shift-graded with the shifts `k`, of size at most `c`, with arguments of height at most `h` over
the symbols `S`, and every closed route of such indices whose relation relates something relates
some pair `(z, z)`, that is, its flow closes (`flowCloses_iff`). -/
structure GradedLetters (E : ι → Term Symbol × Term Symbol) (Pos : ι → Prop)
    (k : Term Symbol → Term Symbol → Int) (h c : Nat) (S : List Symbol) : Prop where
  graded : ∀ j, Pos j → ShiftGraded (k (E j).1 (E j).2) (E j).1 (E j).2
  heights : ∀ j, Pos j → flowHeight (E j).1 (E j).2 ≤ h
  shifts : ∀ j, Pos j → (k (E j).1 (E j).2).natAbs ≤ c
  over : ∀ j, Pos j → Over S (E j).1 ∧ Over S (E j).2
  closes : ∀ w : List ι, (∀ i ∈ w, Pos i) → w.IsChain (Partners E) →
    (∀ i ∈ w.getLast?, ∀ i' ∈ w.head?, Partners E i i') → (∃ x y, wordPairs E w x y) →
      ∃ z, wordPairs E w z z

variable {E : ι → Term Symbol × Term Symbol} {Pos : ι → Prop}
  {k : Term Symbol → Term Symbol → Int} {h c : Nat} {S : List Symbol}

/-! ## Two record lows in one state -/

/-- **Two record lows in one state give a contradiction**: if a route `u v` of indices with a
position relates something, is not a rectangle, has the state of `u` (the same right pairs and
the same last index), and the shifts along `v` add up to less than `0`, then the closed route `v`
has powers whose flows have arguments of unbounded height, against Proposition "Route flows"(2)
(`powers_height_le`). -/
theorem false_of_same_state (hG : GradedLetters E Pos k h c S) {u v : List ι}
    (hpos : ∀ i ∈ u ++ v, Pos i) (hchain : (u ++ v).IsChain (Partners E))
    (hdef : ∃ x y, wordPairs E (u ++ v) x y) (hrect : ¬ Rectangle (wordPairs E (u ++ v)))
    (hlast : u.getLast? = v.getLast?)
    (hstate : rightPairs (wordPairs E (u ++ v)) = rightPairs (wordPairs E u))
    (hshift : (v.map fun i => k (E i).1 (E i).2).sum < 0) : False := by
  have hv : v ≠ [] := by
    rintro rfl
    simp at hshift
  obtain ⟨j, js, rfl⟩ := List.exists_cons_of_ne_nil hv
  have hch := List.isChain_append.mp hchain
  have hposv : ∀ i ∈ j :: js, Pos i := fun i hi => hpos i (List.mem_append_right _ hi)
  have hclose : ∀ i ∈ (j :: js).getLast?, ∀ i' ∈ (j :: js).head?, Partners E i i' := by
    intro i hi i' hi'
    rw [← hlast] at hi
    exact hch.2.2 i hi i' hi'
  obtain ⟨x, y, hxy⟩ := hdef
  have hxy' := hxy
  rw [wordPairs_append] at hxy'
  obtain ⟨z, hxz, hzy⟩ := hxy'
  -- the closed route `v` closes, so the flows of its powers have bounded heights
  obtain ⟨z₀, hz₀⟩ := hG.closes (j :: js) hposv hch.2.1 hclose ⟨z, y, hzy⟩
  obtain ⟨a₀, b₀, hf₀, hc₀⟩ := (flowCloses_iff _).mpr ⟨z₀, hz₀⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ n (a b : Term Symbol),
      FlowOf (pathOfWord E j (powerTail j js n)) a b → height a ≤ K :=
    ⟨_, fun n a b hab => (powers_height_le E j js hf₀ hc₀ n a b hab).1⟩
  -- the words `u v^(n+1)` all have the state of `u`
  have hst : ∀ n, rightPairs (wordPairs E (u ++ j :: powerTail j js n)) =
      rightPairs (wordPairs E u) := by
    intro n
    induction n with
    | zero => exact hstate
    | succ n ih =>
      have e : u ++ j :: powerTail j js (n + 1) = (u ++ j :: js) ++ (j :: powerTail j js n) := by
        simp [powerTail]
      rw [e, wordPairs_append, rightPairs_relComp_congr hstate, ← wordPairs_append, ih]
  -- that state is not full
  have hfull : ¬ Full (rightPairs (wordPairs E u)) := by
    rw [← hstate]
    exact fun hF => hrect ((rectangle_iff_full_of_word E (by simp) ⟨x, y, hxy⟩).mpr hF)
  -- so the flows of the powers `v^(n+1)` are defined and not disjoint
  have hpow : ∀ n, ∃ a b, FlowOf (pathOfWord E j (powerTail j js n)) a b ∧
      ¬ ResourceOverlay.Disjoint a b := by
    intro n
    have hzz : rightPairs (wordPairs E u) z z := ⟨x, hxz, hxz⟩
    rw [← hst n] at hzz
    obtain ⟨x', h₁, -⟩ := hzz
    rw [wordPairs_append] at h₁
    obtain ⟨m, -, hm⟩ := h₁
    obtain ⟨a, b, hf⟩ := exists_flowOf_of_realizes hm
    refine ⟨a, b, hf, fun hd => hfull ?_⟩
    have hR : Rectangle (wordPairs E (j :: powerTail j js n)) := (disjoint_iff_of_flowOf hf).mp hd
    have hR' : Rectangle (wordPairs E (u ++ j :: powerTail j js n)) := by
      rw [wordPairs_append]
      exact Rectangle.comp_left hR
    rw [← hst n]
    exact hR'.full
  -- the flow of `v^(K+1)` has the shift `(K+1)` times that of `v`, at most `-(K+1)`
  obtain ⟨a, b, hf, hd⟩ := hpow K
  have hsg := shiftGraded_of_flowOf k _ (allRules_pathOfWord E j (powerTail j js K)
    fun i hi => hG.graded i (hposv i (by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact List.mem_cons_self
      · exact mem_of_mem_powerTail K hi))) hf
  rw [shiftSum_pathOfWord, sum_powerTail] at hsg
  obtain ⟨x₀, hxa, hxb⟩ := exists_common_of_not_disjoint hd
  obtain ⟨i₁, hi₁⟩ := exists_placeAt (d := 0) hxa
  obtain ⟨i₂, hi₂⟩ := exists_placeAt (d := 0) hxb
  have e := hsg.2.2 x₀ i₁ i₂ hi₁ hi₂
  have hle := placeAt_le hi₁
  have hKa := hK K a b hf
  have hmul : ((K : Int) + 1) * ((j :: js).map fun i => k (E i).1 (E i).2).sum ≤
      ((K : Int) + 1) * (-1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-! ## Record lows -/

/-- The places `i + 1`, for `i < n`, where the sequence `s` is below all its earlier values: the
**record lows** of `s` up to `n`, each written `i` for the place `i + 1`. -/
def recordLows (s : Nat → Int) (n : Nat) : Finset Nat :=
  (Finset.range n).filter fun i => ∀ m ≤ i, s (i + 1) < s m

theorem recordLows_succ (s : Nat → Int) (n : Nat) :
    recordLows s (n + 1) =
      if ∀ m ≤ n, s (n + 1) < s m then insert n (recordLows s n) else recordLows s n := by
  unfold recordLows
  rw [Finset.range_add_one, Finset.filter_insert]

theorem recordLows_mono (s : Nat → Int) {m n : Nat} (h : m ≤ n) :
    recordLows s m ⊆ recordLows s n :=
  Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h)

/-- **Each record low is at most `c` below the earlier values**, so a sequence that starts at `0`
and falls by at most `c` at each step stays above `-c` times the number of its record lows. -/
theorem le_of_recordLows (s : Nat → Int) (c : Nat) (h0 : s 0 = 0)
    (hstep : ∀ m, s m - c ≤ s (m + 1)) :
    ∀ n, -((c : Int) * (recordLows s n).card) ≤ s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [h0]
      have := Int.mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg (recordLows s 0).card)
      omega
    | succ n =>
      by_cases hr : ∀ m ≤ n, s (n + 1) < s m
      · have hc : (recordLows s (n + 1)).card = (recordLows s n).card + 1 := by
          rw [recordLows_succ, ite_eq_left_of_eq_true _ _ (eq_true hr),
            Finset.card_insert_of_notMem]
          intro hn
          exact Finset.notMem_range_self (Finset.mem_filter.mp hn).1
        have h₁ := ih n (Nat.lt_succ_self n)
        have h₂ := hstep n
        rw [hc]
        push_cast
        rw [Int.mul_add, Int.mul_one]
        omega
      · obtain ⟨m, hm, hle⟩ : ∃ m ≤ n, s m ≤ s (n + 1) := by
          apply Classical.byContradiction
          intro hne
          apply hr
          intro m hm
          apply Classical.byContradiction
          intro hlt
          exact hne ⟨m, hm, by omega⟩
        have h₁ := ih m (by omega)
        have h₂ : ((recordLows s m).card : Int) ≤ (recordLows s (n + 1)).card :=
          Int.ofNat_le.mpr (Finset.card_le_card (recordLows_mono s (by omega)))
        have h₃ := Int.mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg c)
        omega

/-! ## The record lows of a word -/

/-- **A word has at most as many record lows as a cover of the states has entries**, so the
shifts along it add up to at least `-c` times that number: at each record low the right argument
of the flow of the first indices has height at most `h` (Lemma "Shift-graded products"(3)), so
their state is a state triple, and two record lows in one state are impossible
(`false_of_same_state`). -/
theorem shift_ge_of_cover (hG : GradedLetters E Pos k h c S)
    {L : List (Term Symbol × List Nat × ι)} (hL : StateCover h S Pos L) {w : List ι}
    (hpos : ∀ i ∈ w, Pos i) (hchain : w.IsChain (Partners E))
    (hdef : ∃ x y, wordPairs E w x y) (hrect : ¬ Rectangle (wordPairs E w)) :
    -((c : Int) * L.length) ≤ (w.map fun i => k (E i).1 (E i).2).sum := by
  obtain ⟨kE, hkE⟩ : ∃ kE : ι → Int, kE = fun i => k (E i).1 (E i).2 := ⟨_, rfl⟩
  rw [← hkE]
  obtain ⟨s, hs⟩ : ∃ s : Nat → Int, ∀ m, s m = ((w.take m).map kE).sum := ⟨_, fun _ => rfl⟩
  have h0 : s 0 = 0 := by
    rw [hs]
    simp
  have hstep : ∀ m, s m - c ≤ s (m + 1) := by
    intro m
    rw [hs, hs, List.take_add_one, List.map_append, List.sum_append]
    cases hm : w[m]? with
    | none =>
      simp only [Option.toList_none, List.map_nil, List.sum_nil]
      omega
    | some i =>
      have h₁ := hG.shifts i (hpos i (List.mem_of_getElem? hm))
      have h₂ : kE i = k (E i).1 (E i).2 := by rw [hkE]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  -- the first indices of `w` relate something and are not a rectangle
  have hdefm : ∀ m, ∃ x y, wordPairs E (w.take m) x y := fun m =>
    exists_left_of_append (l' := w.drop m) (by rw [List.take_append_drop]; exact hdef)
  have hrectm : ∀ m, ¬ Rectangle (wordPairs E (w.take m)) := fun m =>
    not_rectangle_left_of_append (l' := w.drop m) (by rw [List.take_append_drop]; exact hrect)
  -- at a record low `i`, the state of the first `i + 1` indices is covered by an entry of `L`
  have hstate : ∀ i ∈ recordLows s w.length, ∃ T ∈ L, (w.take (i + 1)).getLast? = some T.2.2 ∧
      rightPairs (wordPairs E (w.take (i + 1))) = sharedPairs T.1 (· ∈ T.2.1) := by
    intro i hi
    obtain ⟨hiw, hlow⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range] at hiw
    have hne : w.take (i + 1) ≠ [] := by
      intro h'
      rw [List.take_eq_nil_iff] at h'
      rcases h' with h' | h'
      · omega
      · subst h'
        simp at hiw
    obtain ⟨j', js', e'⟩ := List.exists_cons_of_ne_nil hne
    have hposm : ∀ i' ∈ j' :: js', Pos i' := fun i' hi' =>
      hpos i' (List.mem_of_mem_take (e' ▸ hi'))
    obtain ⟨x, y, hxy⟩ := hdefm (i + 1)
    rw [e'] at hxy
    obtain ⟨a, b, hf⟩ := exists_flowOf_of_realizes hxy
    -- the right argument has height at most `h`: every final part has a negative shift
    have hb : height b ≤ h + 0 := by
      refine right_height_le_of_flowOf k h 0 _
        (allRules_pathOfWord E j' js' fun i' hi' => hG.graded i' (hposm i' hi'))
        ((rightHeight_le_maxHeight _).trans (maxHeight_le_of_allRules _
          (allRules_pathOfWord E j' js' fun i' hi' => hG.heights i' (hposm i' hi'))))
        (fun q r hqr => ?_) hf
      obtain ⟨js₁, j'', js₂, hjs, rfl, rfl⟩ := pathOfWord_split E j' js' q r hqr
      have hsum := shiftSum_appendPath k (pathOfWord E j' js₁) (pathOfWord E j'' js₂)
      rw [← hqr, shiftSum_pathOfWord, shiftSum_pathOfWord, shiftSum_pathOfWord, ← hkE,
        ← e'] at hsum
      have hlen : (j' :: js').length = i + 1 := by
        rw [← e', List.length_take]
        omega
      rw [hjs] at hlen
      simp only [List.length_cons, List.length_append] at hlen
      have htake : (j' :: js₁) = w.take (js₁.length + 1) := by
        have : (j' :: js₁) = (w.take (i + 1)).take (js₁.length + 1) := by
          rw [e', hjs]
          simp
        rw [this, List.take_take]
        congr 1
        omega
      have hlt := hlow (js₁.length + 1) (by omega)
      rw [hs, hs, ← htake] at hlt
      rw [shiftSum_pathOfWord, ← hkE]
      omega
    obtain ⟨jl, hjl⟩ : ∃ jl, (w.take (i + 1)).getLast? = some jl := by
      rw [e']
      exact ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil j' js')⟩
    have hjlw : jl ∈ w := List.mem_of_mem_take (List.mem_of_getLast? hjl)
    obtain ⟨T, hT, hTj, hTr⟩ := hL b (fun x => ¬ Term.Absent x a ∧ ¬ Term.Absent x b) jl
      ⟨by omega, (over_of_flowOf_rules (allRules_pathOfWord E j' js'
        fun i' hi' => hG.over i' (hposm i' hi')) hf).2, fun x hx => hx.2, hpos jl hjlw⟩
    refine ⟨T, hT, by rw [hTj]; exact hjl, ?_⟩
    rw [e']
    change rightPairs (pathOfWord E j' js').realizes = _
    rw [rightPairs_eq_sharedPairs hf, sharedPairs_eq hTr]
  -- choose an entry of `L` for each record low
  have hspec : ∀ i, ∃ n : Nat, i ∈ recordLows s w.length →
      ∃ T : Term Symbol × List Nat × ι, L[n]? = some T ∧
      (w.take (i + 1)).getLast? = some T.2.2 ∧
        rightPairs (wordPairs E (w.take (i + 1))) = sharedPairs T.1 (· ∈ T.2.1) := by
    intro i
    by_cases hi : i ∈ recordLows s w.length
    · obtain ⟨T, hT, h₁, h₂⟩ := hstate i hi
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hT
      exact ⟨n, fun _ => ⟨T, hn, h₁, h₂⟩⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  obtain ⟨f, hf⟩ : ∃ f : Nat → Nat, ∀ i, i ∈ recordLows s w.length →
      ∃ T : Term Symbol × List Nat × ι, L[f i]? = some T ∧
      (w.take (i + 1)).getLast? = some T.2.2 ∧
        rightPairs (wordPairs E (w.take (i + 1))) = sharedPairs T.1 (· ∈ T.2.1) :=
    ⟨fun i => Classical.choose (hspec i), fun i => Classical.choose_spec (hspec i)⟩
  have hmaps : Set.MapsTo f (recordLows s w.length) (Finset.range L.length) := by
    intro i hi
    obtain ⟨T, hT, -⟩ := hf i hi
    exact Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hT).1
  -- two record lows with one entry of `L` would be in one state
  have hsame : ∀ i ∈ recordLows s w.length, ∀ i' ∈ recordLows s w.length, i < i' →
      f i = f i' → False := by
    intro i hi i' hi' hii' hff
    obtain ⟨T, hT, hl, hr⟩ := hf i hi
    obtain ⟨T', hT', hl', hr'⟩ := hf i' hi'
    rw [hff, hT'] at hT
    obtain rfl := Option.some.inj hT
    have hi'w : i' < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hi').1
    have hlow' := (Finset.mem_filter.mp hi').2
    have huv : w.take (i + 1) ++ (w.take (i' + 1)).drop (i + 1) = w.take (i' + 1) := by
      have := List.take_append_drop (i + 1) (w.take (i' + 1))
      rwa [List.take_take, Nat.min_eq_left (by omega)] at this
    have hvne : (w.take (i' + 1)).drop (i + 1) ≠ [] := by
      intro h'
      have := congrArg List.length h'
      simp only [List.length_drop, List.length_take, List.length_nil] at this
      omega
    refine false_of_same_state hG (u := w.take (i + 1)) (v := (w.take (i' + 1)).drop (i + 1))
      (by rw [huv]; exact fun x hx => hpos x (List.mem_of_mem_take hx))
      (by rw [huv]; exact hchain.take _) (by rw [huv]; exact hdefm _)
      (by rw [huv]; exact hrectm _) ?_ (by rw [huv, hr, hr']) ?_
    · obtain ⟨jv, hjv⟩ : ∃ jv, ((w.take (i' + 1)).drop (i + 1)).getLast? = some jv :=
        ⟨_, List.getLast?_eq_some_getLast hvne⟩
      have h₁ := List.getLast?_append (l := w.take (i + 1)) (l' := (w.take (i' + 1)).drop (i + 1))
      rw [huv, hl', hjv, Option.some_or] at h₁
      rw [hl, hjv]
      exact h₁
    · rw [← hkE]
      have hs' := congrArg (fun l => (l.map kE).sum) huv
      simp only [List.map_append, List.sum_append] at hs'
      have hlt := hlow' (i + 1) (by omega)
      rw [hs, hs] at hlt
      omega
  have hinj : Set.InjOn f (recordLows s w.length) := by
    intro i hi i' hi' hff
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exact (hsame i hi i' hi' hlt hff).elim
    · exact heq
    · exact (hsame i' hi' i hi hgt hff.symm).elim
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hcard
  have hb := le_of_recordLows s c h0 hstep w.length
  rw [hs, List.take_length] at hb
  have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcard) (Int.natCast_nonneg c)
  omega

/-! ## The bounds -/

/-- **The left bound** of Theorem "Shift-graded clauses"(1): the left argument of the flow of a
route of indices with a position has height at most `h + c ν`, for the length `ν` of any cover of
the states. Every first part of the route whose relation is not a rectangle is a word as in
`shift_ge_of_cover`, and Lemma "Shift-graded products"(2) gives the bound. -/
theorem left_height_le_of_cover (hG : GradedLetters E Pos k h c S)
    {L : List (Term Symbol × List Nat × ι)} (hL : StateCover h S Pos L) {j : ι} {js : List ι}
    (hpos : ∀ i ∈ j :: js, Pos i) (hroute : (j :: js).IsChain (Partners E))
    {a b : Term Symbol} (hf : FlowOf (pathOfWord E j js) a b) : height a ≤ h + c * L.length := by
  have hk := allRules_pathOfWord (Q := fun a b => ShiftGraded (k a b) a b) E j js
    fun i hi => hG.graded i (hpos i hi)
  have hh : leftHeight (pathOfWord E j js) ≤ h :=
    (leftHeight_le_maxHeight _).trans (maxHeight_le_of_allRules _
      (allRules_pathOfWord E j js fun i hi => hG.heights i (hpos i hi)))
  refine left_height_le_of_flowOf k h (c * L.length) _ hk hh (fun q r hqr hq => ?_) hf
  obtain ⟨js₁, j', js₂, rfl, rfl, rfl⟩ := pathOfWord_split E j js q r hqr
  have hdefq : ∃ x y, wordPairs E (j :: js₁) x y := by
    have hr := realizes_of_flowOf hf
    rw [hqr, realizes_appendPath] at hr
    obtain ⟨z, hz, -⟩ := hr
    exact ⟨a, z, hz⟩
  have hsplit : j :: (js₁ ++ j' :: js₂) = (j :: js₁) ++ (j' :: js₂) := rfl
  have hposq : ∀ i ∈ j :: js₁, Pos i := fun i hi =>
    hpos i (hsplit ▸ List.mem_append_left _ hi)
  have hchq : (j :: js₁).IsChain (Partners E) :=
    (List.isChain_append.mp (hsplit ▸ hroute)).1
  have := shift_ge_of_cover hG hL hposq hchq hdefq hq
  rw [shiftSum_pathOfWord]
  push_cast
  omega

/-- The letters with their two arguments exchanged: the programme with the signs of the two
literals of each index exchanged. -/
def swapLetters (E : ι → Term Symbol × Term Symbol) (i : ι) : Term Symbol × Term Symbol :=
  ((E i).2, (E i).1)

theorem wordPairs_swap_single (E : ι → Term Symbol × Term Symbol) (i : ι) (x y : Term Symbol) :
    wordPairs (swapLetters E) [i] x y ↔ wordPairs E [i] y x := by
  change (∃ ρ : Nat → Term Symbol, (E i).2.subst ρ = x ∧ (E i).1.subst ρ = y) ↔
    ∃ ρ : Nat → Term Symbol, (E i).1.subst ρ = y ∧ (E i).2.subst ρ = x
  exact ⟨fun ⟨ρ, h₁, h₂⟩ => ⟨ρ, h₂, h₁⟩, fun ⟨ρ, h₁, h₂⟩ => ⟨ρ, h₂, h₁⟩⟩

/-- **A word read backwards**, in the programme with the arguments exchanged, relates the pairs
of the word exchanged. -/
theorem wordPairs_swap_reverse (E : ι → Term Symbol × Term Symbol) :
    ∀ (l : List ι) (x y : Term Symbol),
      wordPairs (swapLetters E) l.reverse x y ↔ wordPairs E l y x
  | [], x, y => ⟨fun h => h.symm, fun h => h.symm⟩
  | i :: l, x, y => by
    rw [List.reverse_cons, wordPairs_append]
    have e : i :: l = [i] ++ l := rfl
    rw [e, wordPairs_append]
    constructor
    · rintro ⟨z, h₁, h₂⟩
      exact ⟨z, (wordPairs_swap_single E i z y).mp h₂, (wordPairs_swap_reverse E l x z).mp h₁⟩
    · rintro ⟨z, h₁, h₂⟩
      exact ⟨z, (wordPairs_swap_reverse E l x z).mpr h₂, (wordPairs_swap_single E i z y).mpr h₁⟩

theorem partners_swap (E : ι → Term Symbol × Term Symbol) (i i' : ι) :
    Partners (swapLetters E) i i' ↔ Partners E i' i :=
  ⟨fun ⟨x, h₁, h₂⟩ => ⟨x, h₂, h₁⟩, fun ⟨x, h₁, h₂⟩ => ⟨x, h₂, h₁⟩⟩

theorem instance_pair_swap (x y a b : Term Symbol) :
    Instance (.pair x y) (.pair a b) ↔ Instance (.pair y x) (.pair b a) := by
  constructor <;>
  · rintro ⟨ρ, hρ⟩
    rw [Term.subst_pair] at hρ
    obtain ⟨h₁, h₂⟩ := Term.pair.inj hρ
    exact ⟨ρ, by rw [Term.subst_pair, h₁, h₂]⟩

/-- **The setting holds for the programme with the arguments exchanged**, with the opposite
shifts and the same `h`, `c` and `S`. -/
theorem GradedLetters.swap (hG : GradedLetters E Pos k h c S) :
    GradedLetters (swapLetters E) Pos (fun a b => -k b a) h c S where
  graded j hj := (hG.graded j hj).swap
  heights j hj := by
    have := hG.heights j hj
    change max (height (E j).2) (height (E j).1) ≤ h
    change max (height (E j).1) (height (E j).2) ≤ h at this
    omega
  shifts j hj := by
    change (-k (E j).1 (E j).2).natAbs ≤ c
    rw [Int.natAbs_neg]
    exact hG.shifts j hj
  over j hj := (hG.over j hj).symm
  closes w hpos hchain hclose hdef := by
    have hw : w = w.reverse.reverse := (List.reverse_reverse w).symm
    obtain ⟨x, y, hxy⟩ := hdef
    rw [hw, wordPairs_swap_reverse] at hxy
    obtain ⟨z, hz⟩ := hG.closes w.reverse (fun i hi => hpos i (List.mem_reverse.mp hi))
      (List.isChain_reverse.mpr (hchain.imp fun a b hab => (partners_swap E a b).mp hab))
      (fun i hi i' hi' => by
        rw [List.getLast?_reverse] at hi
        rw [List.head?_reverse] at hi'
        exact (partners_swap E i' i).mp (hclose i' hi' i hi))
      ⟨y, x, hxy⟩
    exact ⟨z, by rw [hw, wordPairs_swap_reverse]; exact hz⟩

/-- **The right bound** of Theorem "Shift-graded clauses"(1), from the left bound on the
programme with the arguments exchanged, whose routes are those of the programme read
backwards. -/
theorem right_height_le_of_cover (hG : GradedLetters E Pos k h c S)
    {L : List (Term Symbol × List Nat × ι)} (hL : StateCover h S Pos L) {j : ι} {js : List ι}
    (hpos : ∀ i ∈ j :: js, Pos i) (hroute : (j :: js).IsChain (Partners E))
    {a b : Term Symbol} (hf : FlowOf (pathOfWord E j js) a b) : height b ≤ h + c * L.length := by
  obtain ⟨j', js', e⟩ := List.exists_cons_of_ne_nil
    (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil j js))
  have hf' : FlowOf (pathOfWord (swapLetters E) j' js') b a := by
    intro x y
    change _ ↔ wordPairs (swapLetters E) (j' :: js') x y
    rw [← e, wordPairs_swap_reverse, instance_pair_swap]
    exact hf y x
  have hpos' : ∀ i ∈ j' :: js', Pos i := fun i hi => hpos i (List.mem_reverse.mp (e ▸ hi))
  have hroute' : (j' :: js').IsChain (Partners (swapLetters E)) := by
    rw [← e]
    exact List.isChain_reverse.mpr (hroute.imp fun a b hab => (partners_swap E b a).mpr hab)
  exact left_height_le_of_cover hG.swap hL hpos' hroute' hf'

/-- **Theorem "Shift-graded clauses"(1), the bound on the routes**: in the setting
`GradedLetters`, both arguments of the flow of every route of indices with a position have
height at most `h + c ν`, for the length `ν` of any cover of the states. -/
theorem flow_heights_le_of_cover (hG : GradedLetters E Pos k h c S)
    {L : List (Term Symbol × List Nat × ι)} (hL : StateCover h S Pos L) {j : ι} {js : List ι}
    (hpos : ∀ i ∈ j :: js, Pos i) (hroute : (j :: js).IsChain (Partners E))
    {a b : Term Symbol} (hf : FlowOf (pathOfWord E j js) a b) :
    height a ≤ h + c * L.length ∧ height b ≤ h + c * L.length :=
  ⟨left_height_le_of_cover hG hL hpos hroute hf, right_height_le_of_cover hG hL hpos hroute hf⟩

end GradedFlows
end Contraction
