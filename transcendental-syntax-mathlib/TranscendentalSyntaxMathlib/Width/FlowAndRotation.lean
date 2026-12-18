import TranscendentalSyntaxMathlib.Width.ClosingRotation
import TranscendentalSyntaxMathlib.Width.RouteFlows

/-!
# (H) for a flow and a rotation

Lemma "Shared values"(3) (RES-141), being placed in Paper IV (Resources) Section 7.9 ("Two
positions per index"), its equivalence for (H). Let `g = [b⁻(t), b⁺(t')]` be a flow whose right
argument is the `k`-tuple `t' = (s'_1, …, s'_k)`, `C_k` the rotation of `k`-tuples, `X` a term that
holds every common variable of `t` and `t'` (the lemma's tuple `x̄`), and `K_e` the shared-value
flows (`SharedValueFlow`). Let every negative position of `Q = g + C_k` be a partner of every
positive one. Then `Q` satisfies (H) on `{b}` exactly when `K_0, …, K_(k-1)` are defined and the
programme `K = K_0 + ⋯ + K_(k-1)` has every negative position a partner of every positive one and
satisfies (H) on `{b}` (`shared_values_three`).

* **The words of `Q`** (`gcFlows`, with the indices `FlowOrRotation`). A word with no `g` is a power
  of the rotation, and its flow is defined and closes (`flowCloses_rotations`). A word with a `g`
  is, up to a cyclic rotation, which keeps closing (`flowCloses_pathOfWord_comm`), the word
  `g C_k^(e_1) g C_k^(e_2) ⋯ g C_k^(e_m)` (`cycleWord`, `exists_cycleWord`).
* **Closing a word of `Q`** (`flowCloses_cycleWord_iff`): the flow of
  `g C_k^(e_1) ⋯ g C_k^(e_m)` is defined and closes exactly when its parts `π' C_k^(e_i) π`,
  `π = [t, X]` and `π' = [X, t']`, taken together in a cycle, realize a pair `(u, u)`; so, by
  products in stages, exactly when the word `K_(e_1) ⋯ K_(e_m)` of `K` has a flow that is defined
  and closes (`flowCloses_cycleWord_iff_shared`).
* **The words of `Q` and of `K`** (`words_close_iff`): when `K_0, …, K_(k-1)` are defined, the flow
  of every word of `Q` is defined and closes exactly when the flow of every word of `K` is; and
  when the flow of every word of `Q` is defined and closes, every `K_e` is defined
  (`sharedValueFlow_of_words_close`).
* **Lemma "Shared values"(3), (H)** (`shared_values_three`), by Proposition "Route flows"(3)
  (RES-130), read on the core's two-literal programmes (`satisfiesH_flowsOn_iff_words`,
  `satisfiesH_and_partners_flowsOn_iff`): for `Q` with its hypothesis on partners, and for `K`, in
  whose case the partners follow.

The hypotheses `k ≥ 2` and that `t` is a `k`-tuple are not used; `k ≥ 1` is. The count of the
lemma (the flows of the words of `Q` are at least `N` and at most `k + k²(N + 1)` in number, for
`N` those of `K`) is in `Width/FlowAndRotationCount.lean`.

Uses, from the core: `ResourcePath.Path` with `realizes`; `GroundBasis.Instance`;
`ResourceInteraction.programme`. From Lean's library: `List.replicate`, `List.flatMap`,
`List.rotate_replicate`, `List.rotate_mod`, `List.append_of_mem`, `List.eq_replicate_iff`. From
this package: `Width/SharedValues.lean` (`pathOf`, `tuple`, `tupleVars`, `rotationPath`,
`rotationPower`, `realizes_rotationPath`, `sharedPart`, `sharedWord`, `split_at_shared`,
`realizes_stages`, `SharedValueFlow`, `sharedValueFlow_iff`, `exists_flowOf_of_realizes`),
`Width/DisjointFlows.lean` (`appendPath`, `withFront`, `withBack`, `realizes_appendPath`),
`Width/DisjointCertificate.lean` (`optRealizes`, `realizes_withFront`, `realizes_withBack`),
`Width/RenamingApart.lean` (`realizes_cons_iff`), `Width/DisjointProducts.lean`
(`realizes_one_iff`), `Width/ClosingRotation.lean` (`FlowCloses`, `flowCloses_iff`),
`Width/ProgrammeWords.lean` (`pathOfWord`, `pathOfWord_append`, `flowCloses_pathOfWord_comm`,
`Partners`), `Width/WordMatchings.lean` (`flowsOn`), `Width/Matchings.lean` (`SatisfiesH`) and
`Width/RouteFlows.lean` (`satisfiesH_flowsOn_iff_words`, `satisfiesH_and_partners_flowsOn_iff`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  GradedFlows

universe u
variable {Symbol : Type u}

/-! ## The programme `g + C_k` -/

/-- The two indices of `Q = g + C_k`: the flow `g` and the rotation `C_k`. -/
inductive FlowOrRotation
  | flow
  | rotation
  deriving DecidableEq

open FlowOrRotation

/-- The flows of `Q = g + C_k`: `g = [t, t']`, with the `k`-tuple `t' = (s'_1, …, s'_k)` given by
the list `l'`, and the rotation `C_k = [(y_1, …, y_k), (y_2, …, y_k, y_1)]`. -/
def gcFlows (nil : Symbol) (t : Term Symbol) (l' : List (Term Symbol)) :
    FlowOrRotation → Term Symbol × Term Symbol
  | flow => (t, tuple nil l')
  | rotation => (tuple nil (tupleVars l'.length), tuple nil ((tupleVars l'.length).rotate 1))

section Words

variable (nil : Symbol) (t : Term Symbol) (l' : List (Term Symbol))

/-- The letters `g C_k^e`. -/
def gcLetters (e : Nat) : List FlowOrRotation :=
  flow :: List.replicate e rotation

/-- The word `g C_k^(e_1) g C_k^(e_2) ⋯ g C_k^(e_m)` of `Q`, after its first `g`. -/
def cycleWord (e : Nat) (es : List Nat) : List FlowOrRotation :=
  List.replicate e rotation ++ es.flatMap gcLetters

/-- **Every word that starts with `g` is a word `g C_k^(e_1) ⋯ g C_k^(e_m)`.** -/
theorem exists_cycleWord : ∀ rest : List FlowOrRotation, ∃ e es, rest = cycleWord e es
  | [] => ⟨0, [], rfl⟩
  | flow :: rest => by
    obtain ⟨e, es, rfl⟩ := exists_cycleWord rest
    exact ⟨0, e :: es, rfl⟩
  | rotation :: rest => by
    obtain ⟨e, es, rfl⟩ := exists_cycleWord rest
    exact ⟨e + 1, es, rfl⟩

theorem pathOf_replicate_rotation :
    ∀ n : Nat, pathOf (gcFlows nil t l' rotation) (List.replicate n (gcFlows nil t l' rotation)) =
      rotationPath nil l'.length n
  | 0 => rfl
  | n + 1 => by
    show Path.cons _ _ (pathOf (gcFlows nil t l' rotation)
      (List.replicate n (gcFlows nil t l' rotation))) = _
    rw [pathOf_replicate_rotation n]
    rfl

/-- `g C_k^e` realizes the pairs of `g` followed by `e` rotations. -/
theorem realizes_gcLetters (e : Nat) (x z : Term Symbol) :
    (pathOfWord (gcFlows nil t l') flow (List.replicate e rotation)).realizes x z ↔
      ∃ v, Instance (.pair x v) (.pair t (tuple nil l')) ∧
        optRealizes (rotationPower nil l'.length e) v z := by
  unfold pathOfWord
  rw [List.map_replicate]
  cases e with
  | zero =>
    show (Path.one t (tuple nil l')).realizes x z ↔ _
    rw [realizes_one_iff]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨_, h, hz⟩ => hz ▸ h⟩
  | succ n =>
    show (Path.cons t (tuple nil l') (pathOf (gcFlows nil t l' rotation)
      (List.replicate n (gcFlows nil t l' rotation)))).realizes x z ↔ _
    rw [realizes_cons_iff, pathOf_replicate_rotation]
    rfl

/-- The open parts `π' C_k^(e_1) π, …, π' C_k^(e_(m-1)) π`, then `π' C_k^(e_m)`. -/
def openParts (X : Term Symbol) : Nat → List Nat → Path Symbol
  | e, [] => withBack (.one X (tuple nil l')) (rotationPower nil l'.length e)
  | e, e' :: es => appendPath (sharedPart t (tuple nil l') X (rotationPower nil l'.length e))
      (openParts X e' es)

variable {nil t l'}

/-- **A word `g C_k^(e_1) ⋯ g C_k^(e_m)` realizes the pairs of `π` followed by its open parts.** -/
theorem realizes_cycleWord {X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X) :
    ∀ (es : List Nat) (e : Nat) (x y : Term Symbol),
      (pathOfWord (gcFlows nil t l') flow (cycleWord e es)).realizes x y ↔
        ∃ u, Instance (.pair x u) (.pair t X) ∧ (openParts nil t l' X e es).realizes u y
  | [], e, x, y => by
    rw [cycleWord, List.flatMap_nil, List.append_nil, realizes_gcLetters]
    simp only [openParts, realizes_withBack, realizes_one_iff, split_at_shared hX]
    constructor
    · rintro ⟨v, ⟨u, hxu, huv⟩, hvy⟩
      exact ⟨u, hxu, v, huv, hvy⟩
    · rintro ⟨u, hxu, v, huv, hvy⟩
      exact ⟨v, ⟨u, hxu, huv⟩, hvy⟩
  | e' :: es, e, x, y => by
    have hw : cycleWord e (e' :: es) = List.replicate e rotation ++ flow :: cycleWord e' es := by
      simp [cycleWord, gcLetters]
    rw [hw, pathOfWord_append, realizes_appendPath]
    simp only [realizes_gcLetters, realizes_cycleWord hX es e', openParts, realizes_appendPath,
      sharedPart, realizes_cons_iff, realizes_withFront, realizes_one_iff, split_at_shared hX]
    constructor
    · rintro ⟨z, ⟨v, ⟨u, hxu, huv⟩, hvz⟩, w, hzw, hwy⟩
      exact ⟨u, hxu, w, ⟨v, huv, z, hvz, hzw⟩, hwy⟩
    · rintro ⟨u, hxu, w, ⟨v, huv, z, hvz, hzw⟩, hwy⟩
      exact ⟨z, ⟨v, ⟨u, hxu, huv⟩, hvz⟩, w, hzw, hwy⟩

/-- The open parts followed by `π` are the parts of the word, one after the other. -/
theorem openParts_then_iff (X : Term Symbol) :
    ∀ (es : List Nat) (e : Nat) (u w : Term Symbol),
      (∃ z, (openParts nil t l' X e es).realizes u z ∧ Instance (.pair z w) (.pair t X)) ↔
        (sharedWord t (tuple nil l') X (rotationPower nil l'.length e)
          (es.map (rotationPower nil l'.length))).realizes u w
  | [], e, u, w => by
    simp only [openParts, sharedWord, sharedPart, List.map_nil, realizes_withBack,
      realizes_cons_iff, realizes_withFront, realizes_one_iff]
    constructor
    · rintro ⟨z, ⟨v, huv, hvz⟩, hzw⟩
      exact ⟨v, huv, z, hvz, hzw⟩
    · rintro ⟨v, huv, z, hvz, hzw⟩
      exact ⟨z, ⟨v, huv, hvz⟩, hzw⟩
  | e' :: es, e, u, w => by
    simp only [openParts, List.map_cons, sharedWord, realizes_appendPath]
    constructor
    · rintro ⟨z, ⟨m, hum, hmz⟩, hzw⟩
      exact ⟨m, hum, (openParts_then_iff X es e' m w).mp ⟨z, hmz, hzw⟩⟩
    · rintro ⟨m, hum, hmw⟩
      obtain ⟨z, hmz, hzw⟩ := (openParts_then_iff X es e' m w).mpr hmw
      exact ⟨z, ⟨m, hum, hmz⟩, hzw⟩

/-- **Closing a word of `Q`**: the flow of `g C_k^(e_1) ⋯ g C_k^(e_m)` is defined and closes
exactly when its parts `π' C_k^(e_1) π, …, π' C_k^(e_m) π`, taken together, realize a pair
`(u, u)`. -/
theorem flowCloses_cycleWord_iff {X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    (e : Nat) (es : List Nat) :
    FlowCloses (pathOfWord (gcFlows nil t l') flow (cycleWord e es)) ↔
      ∃ u, (sharedWord t (tuple nil l') X (rotationPower nil l'.length e)
        (es.map (rotationPower nil l'.length))).realizes u u := by
  rw [flowCloses_iff]
  simp only [realizes_cycleWord hX, ← openParts_then_iff]
  constructor
  · rintro ⟨x, u, hxu, hux⟩
    exact ⟨u, x, hux, hxu⟩
  · rintro ⟨u, x, hux, hxu⟩
    exact ⟨x, u, hxu, hux⟩

/-- **Closing a word of `Q`, on the shared-value flows**: given flows `κ e` of the parts
`π' C_k^e π`, the shared-value flows `K_e`, the flow of `g C_k^(e_1) ⋯ g C_k^(e_m)` is defined
and closes exactly when that of the word `K_(e_1) ⋯ K_(e_m)` is. -/
theorem flowCloses_cycleWord_iff_shared {X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    {κ : Nat → Term Symbol × Term Symbol} (hκ : ∀ e, SharedValueFlow nil t X l' e (κ e))
    (e : Nat) (es : List Nat) :
    FlowCloses (pathOfWord (gcFlows nil t l') flow (cycleWord e es)) ↔
      FlowCloses (pathOfWord κ e es) := by
  have hκ' : ∀ e, FlowOf (sharedPart t (tuple nil l') X (rotationPower nil l'.length e))
      (κ e).1 (κ e).2 := fun e => (sharedValueFlow_iff nil t X l' e (κ e)).mp (hκ e)
  have hKs : List.Forall₂
      (fun c K => FlowOf (sharedPart t (tuple nil l') X c) K.1 K.2)
      (es.map (rotationPower nil l'.length)) (es.map κ) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun e _ => hκ' e
  rw [flowCloses_cycleWord_iff hX, flowCloses_iff]
  exact exists_congr fun u => realizes_stages hKs _ (κ e) (hκ' e) u u

/-- **A word with no `g` closes**: the flow of `k` rotations, or of any number, is defined and
closes, as one value for all the slots solves its equations. -/
theorem flowCloses_rotations (n : Nat) :
    FlowCloses (pathOfWord (gcFlows nil t l') rotation (List.replicate n rotation)) := by
  rw [flowCloses_iff]
  refine ⟨tuple nil (List.replicate l'.length (.var 0)), ?_⟩
  unfold pathOfWord
  rw [List.map_replicate, pathOf_replicate_rotation, realizes_rotationPath]
  exact ⟨_, List.length_replicate, rfl, by rw [List.rotate_replicate]⟩

/-- **Every word of `Q` closes exactly when every word `g C_k^(e_1) ⋯ g C_k^(e_m)` does**: a word
with a `g` is one of them up to a cyclic rotation, and a word with no `g` closes. -/
theorem words_close_iff_cycleWords :
    (∀ j js, FlowCloses (pathOfWord (gcFlows nil t l') j js)) ↔
      ∀ e es, FlowCloses (pathOfWord (gcFlows nil t l') flow (cycleWord e es)) := by
  constructor
  · intro h e es
    exact h flow _
  · intro h j js
    cases j with
    | flow =>
      obtain ⟨e, es, rfl⟩ := exists_cycleWord js
      exact h e es
    | rotation =>
      by_cases hf : flow ∈ js
      · obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hf
        rw [flowCloses_pathOfWord_comm]
        obtain ⟨e, es, he⟩ := exists_cycleWord (w₂ ++ rotation :: w₁)
        rw [he]
        exact h e es
      · have hjs : js = List.replicate js.length rotation := by
          refine List.eq_replicate_iff.mpr ⟨rfl, fun c hc => ?_⟩
          cases c with
          | flow => exact absurd hc hf
          | rotation => rfl
        rw [hjs]
        exact flowCloses_rotations js.length

end Words

/-! ## The words of `Q` and the words of `K` -/

section SharedValues

variable {nil : Symbol} {t X : Term Symbol} {l' : List (Term Symbol)}

theorem sharedValueFlow_mod {e : Nat} {K : Term Symbol × Term Symbol} :
    SharedValueFlow nil t X l' (e % l'.length) K ↔ SharedValueFlow nil t X l' e K := by
  unfold SharedValueFlow
  rw [List.rotate_mod]

/-- **When the flow of every word of `Q` is defined and closes, every shared-value flow `K_e` is
defined**: the word `g C_k^e` closes. -/
theorem sharedValueFlow_of_words_close
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    (h : ∀ j js, FlowCloses (pathOfWord (gcFlows nil t l') j js)) (e : Nat) :
    ∃ K, SharedValueFlow nil t X l' e K := by
  obtain ⟨u, hu⟩ := (flowCloses_cycleWord_iff hX e []).mp (h flow (cycleWord e []))
  obtain ⟨a, a', ha⟩ := exists_flowOf_of_realizes (p := sharedPart t (tuple nil l') X
    (rotationPower nil l'.length e)) hu
  exact ⟨(a, a'), (sharedValueFlow_iff nil t X l' e (a, a')).mpr ha⟩

/-- **The words of `Q` and of `K`.** When `κ i` is the shared-value flow `K_i` for each
`i < k`, the flow of every word of `Q = g + C_k` is defined and closes exactly when the flow of
every word of `K = K_0 + ⋯ + K_(k-1)` is. -/
theorem words_close_iff
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    (hk : 0 < l'.length) {κ : Fin l'.length → Term Symbol × Term Symbol}
    (hκ : ∀ i : Fin l'.length, SharedValueFlow nil t X l' i.val (κ i)) :
    (∀ j js, FlowCloses (pathOfWord (gcFlows nil t l') j js)) ↔
      ∀ i is, FlowCloses (pathOfWord κ i is) := by
  let fin : Nat → Fin l'.length := fun e => ⟨e % l'.length, Nat.mod_lt _ hk⟩
  have hκN : ∀ e, SharedValueFlow nil t X l' e (κ (fin e)) :=
    fun e => sharedValueFlow_mod.mp (hκ (fin e))
  have hpath : ∀ e es, pathOfWord (fun e => κ (fin e)) e es =
      pathOfWord κ (fin e) (es.map fin) := by
    intro e es
    simp only [pathOfWord, List.map_map]
    rfl
  rw [words_close_iff_cycleWords]
  constructor
  · intro h i is
    have hc := (flowCloses_cycleWord_iff_shared hX hκN i.val (is.map Fin.val)).mp (h _ _)
    have hfin : ∀ j : Fin l'.length, fin j.val = j := fun j => Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [hpath, hfin, List.map_map] at hc
    have hmap : (fin ∘ Fin.val : Fin l'.length → Fin l'.length) = id := funext hfin
    rw [hmap, List.map_id] at hc
    exact hc
  · intro h e es
    rw [flowCloses_cycleWord_iff_shared hX hκN e es, hpath]
    exact h _ _

end SharedValues

/-! ## Lemma "Shared values"(3), (H) -/

/-- **Lemma "Shared values"(3), its equivalence for (H)** (RES-141, being placed in Paper IV
(Resources) Section 7.9, "Two positions per index"). Let `g = [b⁻(t), b⁺(t')]` with the `k`-tuple
`t'`, `k ≥ 1`, let `X` hold every common variable of `t` and `t'`, and let every negative position
of `Q = g + C_k` be a partner of every positive one. Then `Q` satisfies (H) on `{b}` exactly when
the shared-value flows `K_0, …, K_(k-1)` are defined and, for any choice `κ` of them, the
programme `K = K_0 + ⋯ + K_(k-1)` has every negative position a partner of every positive one and
satisfies (H) on `{b}`. -/
theorem shared_values_three (nil b : Symbol) {t X : Term Symbol} {l' : List (Term Symbol)}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    (hk : 0 < l'.length) (hpart : ∀ i i', Partners (gcFlows nil t l') i i') :
    SatisfiesH (programme (flowsOn b (gcFlows nil t l'))) (· = b) ↔
      (∀ e < l'.length, ∃ K, SharedValueFlow nil t X l' e K) ∧
        ∀ κ : Fin l'.length → Term Symbol × Term Symbol,
          (∀ i : Fin l'.length, SharedValueFlow nil t X l' i.val (κ i)) →
            (∀ i i', Partners κ i i') ∧ SatisfiesH (programme (flowsOn b κ)) (· = b) := by
  rw [satisfiesH_flowsOn_iff_words (R := fun x => x = b) rfl hpart]
  constructor
  · intro h
    refine ⟨fun e _ => sharedValueFlow_of_words_close hX h e, fun κ hκ => ?_⟩
    have hK := (satisfiesH_and_partners_flowsOn_iff (b := b) (R := (· = b)) rfl).2
      ((words_close_iff hX hk hκ).1 h)
    exact ⟨hK.2, hK.1⟩
  · rintro ⟨hK, hall⟩
    choose κ hκ using fun i : Fin l'.length => hK i i.isLt
    obtain ⟨hp, hH⟩ := hall κ hκ
    exact (words_close_iff hX hk hκ).2
      ((satisfiesH_and_partners_flowsOn_iff (b := b) (R := (· = b)) rfl).1 ⟨hH, hp⟩)

end Matchings
end Contraction
