import TranscendentalSyntaxMathlib.Width.PermutationCycles
import TranscendentalSyntaxMathlib.Width.ShiftGradedClauses
import TranscendentalSyntaxMathlib.Width.SlotProducts

/-!
# Two clauses suffice: the programme `Q` and hypothesis (H)

Theorem 7.20 "Two clauses suffice" (RES-131) of Paper IV (Resources), Section 7.9 ("Two positions
per index"), parts (1) and (2), with their proof (Appendix A.6). Let `P` be a one-symbol
programme on `R`, on the symbol `b` (`OneSymbol`), in which every negative position is a partner
of every positive one, and let `e 0, …, e n` be its indices with positions on `R`. With the
parallel clause `G := E_{e 0} × ⋯ × E_{e n}` (`parallelFlow`, `slotProduct` of
`Width/SlotProducts.lean`) and the rotation `C_k` (`rotationFlow`), `Q := G + C_k` is
`twoClauses`, indexed by `Bool`.

* **(1)** `Q` is a one-symbol programme on `R` in which every negative position is a partner of
  every positive one, and `hgt(Q) ≤ hgt(P) + n`, with `k = n + 1` (`OneSymbol.twoClauses_one`):
  the arguments of `G` hold those of `P`, renamed, at depth at most `n`
  (`OneSymbol.hgt_twoClauses_le`), and two tuples have a common instance slot by slot
  (`partners_twoClauseFlows`).
* **(2)** `P` satisfies (H) on `R` exactly when `Q` does (`OneSymbol.satisfiesH_iff_twoClauses`).
  On both sides, by Proposition 7.19 "Route flows" (3) (RES-130, `OneSymbol.satisfiesH_iff_words`),
  (H) says that the flow of every word is defined and closes.
  * **Product form** (`productForm`, `wordPairs_twoClauseFlows_iff`): a word of `Q` relates
    `(x_0, …, x_n)` to `(y_0, …, y_n)` exactly when each `x_l` is related to `y_{σ l}` by a word
    `S l` of `P`, empty or not, for a permutation `σ` of the slots. This is the product
    `(F_1 × ⋯ × F_k) C_k^e` of the proof, where `σ` is `j ↦ j - e`; the proof here uses only
    that `σ` is a permutation. `G` adds `e l` in front of `S l`, and `C_k` moves the content of
    slot `l` to `l - 1`, the paper's `C_k (F_1 × ⋯ × F_k) = (F_k × F_1 × ⋯ × F_{k-1}) C_k`.
  * **Closing** (`flowCloses_twoClauseFlows_iff`): a word of `Q` closes exactly when values
    `x_l` exist with `x_l` related to `x_{σ l}` by `S l`. Along each cycle of `σ`
    (`exists_values_iff`, `Width/PermutationCycles.lean`) the words met make one word of `P`
    (`exists_word_alongCycle`), which closes under (H) (`OneSymbol.exists_wordPairs_self`).
  * **One index in the first slot** (`runBlock`, `productForm_runBlock`,
    `exists_word_productForm`): `C_k^(k-p) G C_k^p` adds `e p` in front of the first slot and
    keeps `σ`, so every word of `P` is the first slot of a word of `Q` with `σ = 1`, which closes
    under (H) for `Q`.

Readings.

* **`k ≥ 1`.** The paper's `k ≥ 1` is the hypothesis that `P` has an index with a position on
  `R`. Here the indices with positions are listed as `e 0, …, e n` (the hypothesis `he`), so
  `k = n + 1 ≥ 1`.
* **Repeated indices.** In the paper `E_1, …, E_k` are the flows of the indices with positions,
  each once, so `k` is the number of those indices: the printed theorem is the case of an
  injective `e`, where `hgt(P) + n` is `hgt(P) + k - 1`. A repeated index puts the same flow in
  two slots; the theorem holds for every `e` onto the indices with positions, so the Lean is more
  general there.
* **Renamed apart.** The flows of the slots are renamed apart by `slot l`, the renaming of the
  instances of an interaction (`Width/SlotProducts.lean`). Any other renaming apart, or other
  variables for `C_k`, gives `Q` up to a renaming of the variables of one clause, which changes
  neither heights (`height_rename`), partners nor (H); so the Lean statement gives the printed one
  for every choice.
* **Slots and variables.** The slots are numbered `0, …, n`, and the variables `y_l` of `C_k` are
  the variables numbered `l`.
* **`Q`.** `Q` is the core's two-literal `programme` of its two flows, `G` at `true` and `C_k` at
  `false`, with the negative positions at `0` and the positive ones at `1`.
* **Finiteness.** The paper's `P` is finite. Here (2) holds for any index type whose indices
  with positions are listed by `e`; finiteness enters (1) only through `hgt`, which needs
  `Fintype ι`.

Uses, from the core: `ResourceInteraction.programme`, `Flow.clause`, `Clause`, `Item` with
`literal.injEq`, `height_rename`; `Term` with `var`, `pair` and `rename`; `slot`;
`ResourcePath.Path.realizes`;
`GroundBasis.Instance` and `Instance.refl`; `ProtectedFork.height`. From this package:
`Width/RouteFlows.lean` (`OneSymbol`, `HasPosition`, `OneSymbol.mem`,
`OneSymbol.satisfiesH_iff_words`, `oneSymbol_flowsOn`, `satisfiesH_flowsOn_iff_words`),
`Width/WordMatchings.lean` (`flowsOn`), `Width/Matchings.lean`
(`SatisfiesH`, `hgt`, `hgt_le`), `Width/ShiftGradedClauses.lean` (`OneSymbol.height_le_hgt`),
`Width/GradedFlows.lean` (`flowHeight`), `Width/ProgrammeWords.lean` (`pathOfWord`,
`Partners`), `Width/RouteRelations.lean` (`wordPairs`, `wordPairs_append`),
`Width/ClosingRotation.lean` (`FlowCloses`, `flowCloses_iff`), `Width/DisjointProducts.lean`
(`realizes_one_iff`), `Width/ShiftGradedPaths.lean` (`instance_left`),
`Width/PermutationCycles.lean` (`AlongCycle`, `exists_values_iff`) and `Width/SlotProducts.lean`
(`slotTuple`, `slotTuple_injective`, `height_slotTuple_le`, `slotProduct`,
`instance_slotProduct_iff`, `instance_slotTuple_rename`, `exists_slotTuple_of_instance`,
`rotationFlow`, `instance_rotationFlow_iff`, `instance_rotationFlow_fst`,
`instance_rotationFlow_snd`). From Mathlib: `Equiv.Perm`, `Equiv.subRight`, `Equiv.trans`,
`Function.minimalPeriod`, `sub_sub`, `sub_neg_eq_add`, `add_sub_cancel_right`, `sub_add_cancel`,
`add_comm`, `zero_add`. From Lean's library, besides the rules of equality and of the
connectives: `Fin.induction`, `Fin.succ`, `Fin.castSucc`, `Fin.val`, `Fin.coeSucc_eq_succ`,
`List.replicate`, `List.mem_cons`, `List.mem_cons_self`, `List.mem_cons_of_mem`, `List.mem_append`,
`List.mem_append_left`, `List.mem_append_right`, `List.not_mem_nil`, `List.ne_nil_of_mem`,
`List.append_assoc`, `List.cons_append`, `List.cons_ne_nil`, `List.exists_cons_of_ne_nil`,
`Nat.le_trans`, `Nat.le_refl`, `Nat.zero_le`, `Nat.add_le_add_right`, `Nat.le_max_left`,
`Nat.le_max_right`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction GroundBasis GradedFlows ProtectedFork

universe u v w
variable {ι : Type u} {Symbol : Type v}

/-! ## The programme `Q` -/

/-- **The parallel clause** `G := E_{e 0} × ⋯ × E_{e n}` (Paper IV, Section 7.9, before Theorem
7.20, there `E_1 × ⋯ × E_k`): the flows of the indices `e 0, …, e n`, side by side. -/
def parallelFlow {n : Nat} (E : ι → Term Symbol × Term Symbol) (e : Fin (n + 1) → ι) :
    Term Symbol × Term Symbol :=
  slotProduct fun l => E (e l)

/-- The two flows of `Q := G + C_k`: the parallel clause at `true` and the rotation at
`false`. -/
def twoClauseFlows {n : Nat} (E : ι → Term Symbol × Term Symbol) (e : Fin (n + 1) → ι) :
    Bool → Term Symbol × Term Symbol
  | true => parallelFlow E e
  | false => rotationFlow n

/-- **The programme `Q := G + C_k`** on the symbol `b` (Paper IV, Section 7.9, before Theorem
7.20): the core's two-literal programme of the parallel clause and the rotation. -/
def twoClauses {n : Nat} (b : Symbol) (E : ι → Term Symbol × Term Symbol)
    (e : Fin (n + 1) → ι) : Bool → Clause Symbol :=
  programme (flowsOn b (twoClauseFlows E e))

variable {R : Symbol → Prop} {b : Symbol} {E : ι → Term Symbol × Term Symbol} {n : Nat}
  {e : Fin (n + 1) → ι}

/-! ## (1) -/

/-- **In `Q`, every negative position is a partner of every positive one**, when the two
positions of each index `e l` of `P` are partners: two tuples have a common instance slot by
slot, and every tuple is an instance of both arguments of the rotation. -/
theorem partners_twoClauseFlows (h : ∀ l, Partners E (e l) (e l)) (c c' : Bool) :
    Partners (twoClauseFlows E e) c c' := by
  cases c <;> cases c'
  · exact ⟨(rotationFlow n).1, instance_rotationFlow_snd _, Instance.refl _⟩
  · exact ⟨(parallelFlow E e).1, instance_rotationFlow_snd _, Instance.refl _⟩
  · exact ⟨(parallelFlow E e).2, Instance.refl _, instance_rotationFlow_fst _⟩
  · choose z hz₁ hz₂ using h
    exact ⟨slotTuple z, instance_slotTuple_rename hz₁, instance_slotTuple_rename hz₂⟩

/-- **`hgt(Q) ≤ hgt(P) + n`**, with `k = n + 1`: the arguments of `G` hold those of `P`, renamed,
at depth at most `n`, and those of `C_k` hold variables at depth at most `n`. -/
theorem OneSymbol.hgt_twoClauses_le [Fintype ι] {P : ι → Clause Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt) (he : ∀ l, HasPosition P R (e l)) :
    hgt (twoClauses b E e) R ≤ hgt P R + n := by
  have hP' : ∀ l, flowHeight (E (e l)).1 (E (e l)).2 ≤ hgt P R := fun l =>
    hP.height_le_hgt (he l)
  have hvar : ∀ f : Fin (n + 1) → Nat,
      height (slotTuple fun l => (.var (f l) : Term Symbol)) ≤ hgt P R + n := fun _ =>
    Nat.le_trans (height_slotTuple_le (H := 0) fun _ => Nat.le_refl 0)
      (Nat.add_le_add_right (Nat.zero_le _) n)
  have h₁ : ∀ c, height (twoClauseFlows E e c).1 ≤ hgt P R + n := by
    intro c
    cases c
    · exact hvar fun l => l
    · show height (slotTuple fun l => (E (e l)).1.rename (slot l)) ≤ hgt P R + n
      exact height_slotTuple_le fun l => by
        rw [height_rename]
        exact Nat.le_trans (Nat.le_max_left _ _) (hP' l)
  have h₂ : ∀ c, height (twoClauseFlows E e c).2 ≤ hgt P R + n := by
    intro c
    cases c
    · exact hvar fun l => ((l + 1 : Fin (n + 1)) : Nat)
    · show height (slotTuple fun l => (E (e l)).2.rename (slot l)) ≤ hgt P R + n
      exact height_slotTuple_le fun l => by
        rw [height_rename]
        exact Nat.le_trans (Nat.le_max_right _ _) (hP' l)
  refine hgt_le fun c a ha _ => ?_
  simp only [twoClauses, programme, Flow.clause, flowsOn, List.mem_cons, List.not_mem_nil,
    or_false, Item.literal.injEq] at ha
  rcases ha with rfl | rfl
  · exact h₁ c
  · exact h₂ c

/-- **Theorem 7.20 "Two clauses suffice" (1)** (RES-131) of Paper IV (Resources), Section 7.9:
`Q` is a one-symbol programme on `R` in which every negative position is a partner of every
positive one, and `hgt(Q) ≤ hgt(P) + k - 1`, here `hgt(P) + n` with `k = n + 1`. -/
theorem OneSymbol.twoClauses_one [Fintype ι] {P : ι → Clause Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt)
    (hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i')
    (he : ∀ i, HasPosition P R i ↔ ∃ l, e l = i) :
    OneSymbol (twoClauses b E e) R b (twoClauseFlows E e) (fun _ => 0) (fun _ => 1) ∧
      (∀ c c', Partners (twoClauseFlows E e) c c') ∧ hgt (twoClauses b E e) R ≤ hgt P R + n :=
  have hpos : ∀ l, HasPosition P R (e l) := fun l => (he _).mpr ⟨l, rfl⟩
  ⟨oneSymbol_flowsOn hP.mem _, partners_twoClauseFlows fun l => hpart _ _ (hpos l) (hpos l),
    hP.hgt_twoClauses_le hpos⟩

/-! ## Words in product form -/

/-- The pairs realized by a word that begins with the index `j`: an instance of the flow of `j`
followed by a pair of the rest of the word. -/
theorem wordPairs_cons {κ : Type w} (F : κ → Term Symbol × Term Symbol) (j : κ) (js : List κ)
    (x y : Term Symbol) :
    wordPairs F (j :: js) x y ↔
      ∃ z, Instance (.pair x z) (.pair (F j).1 (F j).2) ∧ wordPairs F js z y := by
  rw [show j :: js = [j] ++ js from rfl, wordPairs_append]
  show (∃ z, (pathOfWord F j []).realizes x z ∧ wordPairs F js z y) ↔ _
  exact exists_congr fun z => and_congr (realizes_one_iff (F j).1 (F j).2 x z) Iff.rfl

/-- **The product form of a word of `Q`** (Paper IV, Section 7.9, after Theorem 7.20, and its
proof in Appendix A.6: each defined flow of a word of `Q` is a product `(F_1 × ⋯ × F_k) C_k^e`):
the word of `P` met in each slot, and the permutation `σ` that sends each slot to the slot where
its content ends. Read from the first letter: `G` adds `e l` in front of the word of slot `l`,
and `C_k` moves the content of each slot `l` to `l - 1`. -/
def productForm {n : Nat} (e : Fin (n + 1) → ι) :
    List Bool → (Fin (n + 1) → List ι) × Equiv.Perm (Fin (n + 1))
  | [] => (fun _ => [], 1)
  | true :: w => (fun l => e l :: (productForm e w).1 l, (productForm e w).2)
  | false :: w =>
    (fun l => (productForm e w).1 (l - 1), (Equiv.subRight 1).trans (productForm e w).2)

/-- **The words of `Q` in product form**: a word `w` of `Q` relates the tuple of the `x l` to `Y`
exactly when `Y` is the tuple of values `y l` with each `x l` related to `y (σ l)` by the word
`S l` of `P`, where `(S, σ)` is the product form of `w`. -/
theorem wordPairs_twoClauseFlows_iff (e : Fin (n + 1) → ι) :
    ∀ (w : List Bool) (x : Fin (n + 1) → Term Symbol) (Y : Term Symbol),
      wordPairs (twoClauseFlows E e) w (slotTuple x) Y ↔
        ∃ y : Fin (n + 1) → Term Symbol, Y = slotTuple y ∧
          ∀ l, wordPairs E ((productForm e w).1 l) (x l) (y ((productForm e w).2 l))
  | [], x, Y => by
    constructor
    · intro h
      exact ⟨x, h.symm, fun _ => rfl⟩
    · rintro ⟨y, rfl, h⟩
      have h' : x = y := funext fun l => h l
      rw [h']
      rfl
  | true :: w, x, Y => by
    rw [wordPairs_cons]
    constructor
    · rintro ⟨Z, hZ, hw⟩
      obtain ⟨x', z, hx', rfl, hz⟩ := (instance_slotProduct_iff (F := fun l => E (e l))).mp hZ
      obtain rfl := slotTuple_injective hx'
      obtain ⟨y, rfl, hy⟩ := (wordPairs_twoClauseFlows_iff e w z Y).mp hw
      exact ⟨y, rfl, fun l => (wordPairs_cons E _ _ _ _).mpr ⟨z l, hz l, hy l⟩⟩
    · rintro ⟨y, rfl, h⟩
      choose z hz hzy using fun l => (wordPairs_cons E _ _ _ _).mp (h l)
      exact ⟨slotTuple z, (instance_slotProduct_iff (F := fun l => E (e l))).mpr
        ⟨x, z, rfl, rfl, hz⟩, (wordPairs_twoClauseFlows_iff e w z _).mpr ⟨y, rfl, hzy⟩⟩
  | false :: w, x, Y => by
    rw [wordPairs_cons]
    show (∃ Z, Instance (.pair (slotTuple x) Z)
        (.pair (rotationFlow n).1 (rotationFlow n).2) ∧ wordPairs (twoClauseFlows E e) w Z Y) ↔
      ∃ y : Fin (n + 1) → Term Symbol, Y = slotTuple y ∧
        ∀ l, wordPairs E ((productForm e w).1 (l - 1)) (x l) (y ((productForm e w).2 (l - 1)))
    constructor
    · rintro ⟨Z, hZ, hw⟩
      obtain ⟨x', hx', rfl⟩ := instance_rotationFlow_iff.mp hZ
      obtain rfl := slotTuple_injective hx'
      obtain ⟨y, rfl, hy⟩ := (wordPairs_twoClauseFlows_iff e w _ Y).mp hw
      refine ⟨y, rfl, fun l => ?_⟩
      have h' := hy (l - 1)
      rwa [sub_add_cancel] at h'
    · rintro ⟨y, rfl, h⟩
      refine ⟨_, instance_rotationFlow_iff.mpr ⟨x, rfl, rfl⟩,
        (wordPairs_twoClauseFlows_iff e w _ _).mpr ⟨y, rfl, fun l => ?_⟩⟩
      have h' := h (l + 1)
      rwa [add_sub_cancel_right] at h'

/-- **A word of `Q` closes exactly when values `x l` exist** with each `x l` related to
`x (σ l)` by the word `S l` of `P`, where `(S, σ)` is the product form of the word. -/
theorem flowCloses_twoClauseFlows_iff (e : Fin (n + 1) → ι) (c : Bool) (cs : List Bool) :
    FlowCloses (pathOfWord (twoClauseFlows E e) c cs) ↔
      ∃ x : Fin (n + 1) → Term Symbol, ∀ l,
        wordPairs E ((productForm e (c :: cs)).1 l) (x l) (x ((productForm e (c :: cs)).2 l)) := by
  rw [flowCloses_iff]
  constructor
  · rintro ⟨Z, hZ⟩
    obtain ⟨Z', hZ', -⟩ := (wordPairs_cons (twoClauseFlows E e) c cs Z Z).mp hZ
    obtain ⟨x, rfl⟩ : ∃ x : Fin (n + 1) → Term Symbol, Z = slotTuple x := by
      cases c <;> exact exists_slotTuple_of_instance (instance_left hZ')
    obtain ⟨y, hy, h⟩ := (wordPairs_twoClauseFlows_iff e (c :: cs) x _).mp hZ
    obtain rfl := slotTuple_injective hy
    exact ⟨x, h⟩
  · rintro ⟨x, h⟩
    exact ⟨slotTuple x, (wordPairs_twoClauseFlows_iff e (c :: cs) x _).mpr ⟨x, rfl, h⟩⟩

/-- The words of the product form of a word of `Q` are made of the indices `e l`. -/
theorem mem_productForm (e : Fin (n + 1) → ι) :
    ∀ (w : List Bool) (l : Fin (n + 1)) (i : ι), i ∈ (productForm e w).1 l → ∃ l', e l' = i
  | [], _, _, h => absurd h List.not_mem_nil
  | true :: w, l, i, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨l, h.symm⟩
    · exact mem_productForm e w l i h
  | false :: w, l, i, h => mem_productForm e w (l - 1) i h

/-! ## (2) -/

/-- **The words of `P` met along a cycle make one word of `P`**: for a permutation `σ` of the
slots and words `S l`, the pairs of one word, made of the letters of the `S l`, are related
through the words met along `m` steps of `σ` from `a`. -/
theorem exists_word_alongCycle (σ : Equiv.Perm (Fin (n + 1))) (S : Fin (n + 1) → List ι) :
    ∀ (a : Fin (n + 1)) (m : Nat), ∃ u : List ι, (∀ i ∈ u, ∃ l, i ∈ S l) ∧
      ∀ x y, wordPairs E u x y → AlongCycle σ (fun l => wordPairs E (S l)) a m x y
  | _, 0 => ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ _ h => h⟩
  | a, m + 1 => by
    obtain ⟨u, hu, h⟩ := exists_word_alongCycle σ S (σ a) m
    refine ⟨S a ++ u, fun i hi => ?_, fun x y hxy => ?_⟩
    · rcases List.mem_append.mp hi with hi | hi
      · exact ⟨a, hi⟩
      · exact hu i hi
    · rw [wordPairs_append] at hxy
      obtain ⟨z, hxz, hzy⟩ := hxy
      exact ⟨z, hxz, h z y hzy⟩

/-- Under (H), a word of `P` over indices with positions, empty or not, relates some value to
itself, by Proposition 7.19 "Route flows" (3) (RES-130). -/
theorem OneSymbol.exists_wordPairs_self {P : ι → Clause Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt)
    (hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i')
    (hH : SatisfiesH P R) :
    ∀ u : List ι, (∀ i ∈ u, HasPosition P R i) → ∃ z, wordPairs E u z z
  | [], _ => ⟨.var 0, rfl⟩
  | j :: js, h => (flowCloses_iff _).mp ((hP.satisfiesH_iff_words hpart).mp hH j js
      (h j List.mem_cons_self) fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))

/-- `q` rotations in front of a word move every slot of its product form back by `q`. -/
theorem productForm_replicate (e : Fin (n + 1) → ι) (w : List Bool) (q : Fin (n + 1)) :
    ∀ l : Fin (n + 1),
      (productForm e (List.replicate q.val false ++ w)).1 l = (productForm e w).1 (l - q) ∧
        (productForm e (List.replicate q.val false ++ w)).2 l = (productForm e w).2 (l - q) := by
  induction q using Fin.induction with
  | zero => intro l; simp
  | succ q ih =>
    intro l
    obtain ⟨h₁, h₂⟩ := ih (l - 1)
    have hq : l - q.succ = l - 1 - q.castSucc := by
      rw [← Fin.coeSucc_eq_succ, add_comm q.castSucc 1, sub_sub]
    rw [hq, ← h₁, ← h₂]
    exact ⟨rfl, rfl⟩

/-- **The block that runs the index `e p` in the first slot**, `C_k^(k-p) G C_k^p` (Paper IV,
Section 7.9, after Theorem 7.20, and its proof in Appendix A.6, there `C_k^{k+1-i} G C_k^{i-1}`),
with `k - p` read as the value of `-p` in `Fin (n + 1)`. -/
def runBlock {n : Nat} (p : Fin (n + 1)) : List Bool :=
  List.replicate (-p).val false ++ true :: List.replicate p.val false

/-- The block `runBlock p` in front of a word adds `e (l + p)` in front of each slot `l` of its
product form, and keeps its permutation. -/
theorem productForm_runBlock (e : Fin (n + 1) → ι) (p : Fin (n + 1)) (w : List Bool)
    (l : Fin (n + 1)) :
    (productForm e (runBlock p ++ w)).1 l = e (l + p) :: (productForm e w).1 l ∧
      (productForm e (runBlock p ++ w)).2 l = (productForm e w).2 l := by
  obtain ⟨h₁, h₂⟩ := productForm_replicate e (true :: (List.replicate p.val false ++ w)) (-p) l
  obtain ⟨h₃, h₄⟩ := productForm_replicate e w p (l - -p)
  rw [runBlock, List.append_assoc, List.cons_append, h₁, h₂]
  show e _ :: (productForm e (List.replicate p.val false ++ w)).1 _ = _ ∧
    (productForm e (List.replicate p.val false ++ w)).2 _ = _
  rw [h₃, h₄, sub_neg_eq_add, add_sub_cancel_right]
  exact ⟨rfl, rfl⟩

/-- **Every word of `P` over the indices `e l` is the first slot of a word of `Q`** whose
permutation is the identity: one block `runBlock p` for each of its letters `e p`. -/
theorem exists_word_productForm (e : Fin (n + 1) → ι) :
    ∀ u : List ι, (∀ i ∈ u, ∃ l, e l = i) → ∃ w : List Bool,
      (u ≠ [] → w ≠ []) ∧ (productForm e w).1 0 = u ∧ ∀ l, (productForm e w).2 l = l
  | [], _ => ⟨[], fun h => absurd rfl h, rfl, fun _ => rfl⟩
  | i :: u, h => by
    obtain ⟨p, rfl⟩ := h i List.mem_cons_self
    obtain ⟨w, -, hw₁, hw₂⟩ :=
      exists_word_productForm e u fun i' hi' => h i' (List.mem_cons_of_mem _ hi')
    refine ⟨runBlock p ++ w, fun _ => List.ne_nil_of_mem (a := true)
      (List.mem_append_left w (List.mem_append_right _ List.mem_cons_self)), ?_, fun l => ?_⟩
    · rw [(productForm_runBlock e p w 0).1, zero_add, hw₁]
    · rw [(productForm_runBlock e p w l).2, hw₂]

/-- **Theorem 7.20 "Two clauses suffice" (2)** (RES-131) of Paper IV (Resources), Section 7.9:
`P` satisfies (H) on `R` exactly when `Q` does. Both say that the flow of every word closes
(Proposition 7.19 "Route flows" (3), RES-130). A word of `Q` closes when the words of `P` met
along the cycles of its product form close; and a word of `P` is the first slot of a word of `Q`
that keeps each slot in place. -/
theorem OneSymbol.satisfiesH_iff_twoClauses {P : ι → Clause Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt)
    (hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i')
    (he : ∀ i, HasPosition P R i ↔ ∃ l, e l = i) :
    SatisfiesH P R ↔ SatisfiesH (twoClauses b E e) R := by
  have hpos : ∀ l, HasPosition P R (e l) := fun l => (he _).mpr ⟨l, rfl⟩
  rw [twoClauses, satisfiesH_flowsOn_iff_words hP.mem
    (partners_twoClauseFlows fun l => hpart _ _ (hpos l) (hpos l))]
  constructor
  · intro hH c cs
    rw [flowCloses_twoClauseFlows_iff]
    refine (exists_values_iff (productForm e (c :: cs)).2
      (fun l => wordPairs E ((productForm e (c :: cs)).1 l))).mpr fun a => ?_
    obtain ⟨u, hu, h⟩ := exists_word_alongCycle (E := E) (productForm e (c :: cs)).2
      (productForm e (c :: cs)).1 a (Function.minimalPeriod (productForm e (c :: cs)).2 a)
    obtain ⟨z, hz⟩ := hP.exists_wordPairs_self hpart hH u fun i hi => by
      obtain ⟨l, hl⟩ := hu i hi
      obtain ⟨l', rfl⟩ := mem_productForm e _ l i hl
      exact hpos l'
    exact ⟨z, h z z hz⟩
  · intro hQ
    refine (hP.satisfiesH_iff_words hpart).mpr fun j js hj hjs => ?_
    obtain ⟨w, hw, hw₁, hw₂⟩ := exists_word_productForm e (j :: js) fun i hi => (he i).mp (by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hj
      · exact hjs i hi)
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (hw (List.cons_ne_nil j js))
    obtain ⟨x, hx⟩ := (flowCloses_twoClauseFlows_iff e c cs).mp (hQ c cs)
    have h₀ := hx 0
    rw [hw₁, hw₂] at h₀
    exact (flowCloses_iff _).mpr ⟨x 0, h₀⟩

end Matchings
end Contraction
