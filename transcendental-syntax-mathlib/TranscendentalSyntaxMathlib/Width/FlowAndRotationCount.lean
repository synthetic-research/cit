import TranscendentalSyntaxMathlib.Width.FlowAndRotation

/-!
# The count of the flows of a flow and a rotation

Lemma "Shared values"(3) (RES-141), being placed in Paper IV (Resources) Section 7.9 ("Two
positions per index"), its count. Let `Q = g + C_k` with `g = [b⁻(t), b⁺(t')]`, `t` and `t'`
`k`-tuples, `k ≥ 1`, let the variables of `X` be the common variables of `t` and `t'` (the lemma's
tuple `x̄`), and let `K = K_0 + ⋯ + K_(k-1)` be a programme of the shared-value flows. If the flows
of the words of `K` are `N` in number, up to renaming, then those of `Q` are at least `N` and at
most `k + k²(N + 1)` (`shared_values_count`). The number of the flows of the words, up to
renaming, is the least length of a list that covers them up to renaming (`WordFlowsNumber`). The
lemma states the count when (H) holds; neither (H) nor the partner property is used.

* **Counting flows by relations** (`coversWords_of_relations`): when every word whose flow is
  defined realizes one of `n` relations, `n` terms cover the flows of the words.
* **The words of `Q`** (`blockWord`, `word_cases`): a word of `Q` is a power `C_k^n` of the
  rotation, or `C_k^a g C_k^(e_1) g ⋯ C_k^(e_m) g C_k^b`, whose path is that of the word
  `g C_k^(e_1) g ⋯ C_k^(e_m) g` (the core of Lemma "Shared values"(1)) between rotations
  (`pathOfWord_blockWord`, `realizes_word`).
* **At most `k + k²(N + 1)`** (`coversWords_gcFlows`): on `k`-tuples a power of the rotation
  realizes the rotation by its exponent modulo `k` (`Rotated`, `optRealizes_iff_rotated_left`,
  `optRealizes_iff_rotated_right`). So `C_k^n` realizes one of `k` relations, and
  `C_k^a g C_k^(e_1) g ⋯ C_k^(e_m) g C_k^b` one of `k · k · (N + 1)`: the exponents `a` and `b`
  modulo `k`, and the middle, `g` alone when `m = 0` and otherwise the flow of the word
  `K_(e_1) ⋯ K_(e_m)` of `K` (`gcRelations`).
* **At least `N`** (`coversWords_shared`): the word `K_(e_1) ⋯ K_(e_m)` of `K` and the word
  `g C_k^(e_1) g ⋯ C_k^(e_m) g` of `Q` have their flows defined together, and words of `K` whose
  words of `Q` have renamed flows have renamed flows (Lemma "Shared values"(1),
  `shared_values_defined`, `shared_values_injective`). So a list that covers the flows of the
  words of `Q` gives one as long that covers those of `K`.

Uses, from the core: `ResourcePath.Path` with `first`, `last` and `realizes`;
`GroundBasis.Instance` and `GroundBasis.Variant`. From Lean's library: `List.replicate`,
`List.flatMap`, `List.range`, `List.rotate_mod`, `Classical.epsilon`, `Nat.find`. From this
package: `Width/SharedValues.lean` (`FlowOf`, `pathOf`, `tuple`, `flowWord`, `sharedPart`,
`sharedWord`, `rotationPath`, `rotationPower`, `realizes_rotationPath`, `realizes_flowWord`,
`realizes_stages`, `SharedValueFlow`, `sharedValueFlow_iff`, `rotationWord`,
`shared_values_defined`, `shared_values_injective`, `instance_first`, `instance_last`,
`realizes_of_flowOf`, `exists_flowOf_of_realizes`), `Width/DisjointFlows.lean` (`appendPath`,
`appendPath_assoc`, `withBack`, `realizes_appendPath`, `variant_trans`, `variant_symm`),
`Width/DisjointCertificate.lean` (`optRealizes`, `realizes_withBack`),
`Width/DisjointProducts.lean` (`variant_of_instances`, `instance_iff_of_variant`,
`realizes_one_iff`), `Width/ClosingRotation.lean` (`tuple_of_instance`, `last_flowWord`),
`Width/ProgrammeWords.lean` (`pathOfWord`, `pathOfWord_append`, `CoversWords`) and
`Width/FlowAndRotation.lean` (`gcFlows`, `pathOf_replicate_rotation`, `sharedValueFlow_mod`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  GradedFlows FlowOrRotation

universe u v
variable {Symbol : Type u}

/-! ## Counting flows by relations -/

/-- **Counting flows by relations.** When every word whose flow is defined realizes, as a
relation, one of the relations of the list `L`, a list of `L.length` terms covers the flows of the
words, up to renaming. -/
theorem coversWords_of_relations {ι : Type v} {E : ι → Term Symbol × Term Symbol}
    (L : List (Term Symbol → Term Symbol → Prop))
    (h : ∀ j js a a', FlowOf (pathOfWord E j js) a a' →
      ∃ R ∈ L, ∀ x y, (pathOfWord E j js).realizes x y ↔ R x y) :
    ∃ M : List (Term Symbol), M.length = L.length ∧ CoversWords E M := by
  have : Nonempty (Term Symbol × Term Symbol) := ⟨(.var 0, .var 0)⟩
  let pick : (Term Symbol → Term Symbol → Prop) → Term Symbol := fun R =>
    let c := Classical.epsilon fun c : Term Symbol × Term Symbol =>
      ∀ x y, Instance (.pair x y) (.pair c.1 c.2) ↔ R x y
    .pair c.1 c.2
  refine ⟨L.map pick, List.length_map _, fun j js a a' hf => ?_⟩
  obtain ⟨R, hR, hRw⟩ := h j js a a' hf
  have hc := Classical.epsilon_spec (p := fun c : Term Symbol × Term Symbol =>
    ∀ x y, Instance (.pair x y) (.pair c.1 c.2) ↔ R x y)
    ⟨(a, a'), fun x y => (hf x y).trans (hRw x y)⟩
  exact ⟨pick R, List.mem_map_of_mem hR,
    variant_of_instances fun x y => ((hf x y).trans (hRw x y)).trans (hc x y).symm⟩

/-- The flows of the words of the programme with the flows `E` are `N` in number, up to renaming:
`N` is the least length of a list that covers them, up to renaming. -/
def WordFlowsNumber {ι : Type v} (E : ι → Term Symbol × Term Symbol) (N : Nat) : Prop :=
  (∃ M : List (Term Symbol), M.length = N ∧ CoversWords E M) ∧
    ∀ M : List (Term Symbol), CoversWords E M → N ≤ M.length

/-! ## The words of `Q` -/

/-- The letters `C_k^e g`. -/
def blockLetters (e : Nat) : List FlowOrRotation :=
  List.replicate e rotation ++ [flow]

/-- The word `C_k^(e_1) g ⋯ C_k^(e_m) g C_k^b`: the word `g C_k^(e_1) g ⋯ C_k^(e_m) g C_k^b` of
`Q` after its first `g`. -/
def blockWord (es : List Nat) (b : Nat) : List FlowOrRotation :=
  es.flatMap blockLetters ++ List.replicate b rotation

theorem blockWord_cons (e : Nat) (es : List Nat) (b : Nat) :
    blockWord (e :: es) b = List.replicate e rotation ++ flow :: blockWord es b := by
  simp [blockWord, blockLetters]

theorem exists_blockWord : ∀ rest : List FlowOrRotation, ∃ es b, rest = blockWord es b
  | [] => ⟨[], 0, rfl⟩
  | flow :: rest => by
    obtain ⟨es, b, rfl⟩ := exists_blockWord rest
    exact ⟨0 :: es, b, by rw [blockWord_cons]; rfl⟩
  | rotation :: rest => by
    obtain ⟨es, b, rfl⟩ := exists_blockWord rest
    cases es with
    | nil => exact ⟨[], b + 1, by simp [blockWord, List.replicate_succ]⟩
    | cons e es => exact ⟨(e + 1) :: es, b, by rw [blockWord_cons, blockWord_cons]; rfl⟩

/-- **The words of `Q`**: a word is a power of the rotation, or
`C_k^a g C_k^(e_1) g ⋯ C_k^(e_m) g C_k^b`. -/
theorem word_cases : ∀ w : List FlowOrRotation,
    (∃ n, w = List.replicate n rotation) ∨
      ∃ a es b, w = List.replicate a rotation ++ flow :: blockWord es b
  | [] => Or.inl ⟨0, rfl⟩
  | flow :: rest => by
    obtain ⟨es, b, rfl⟩ := exists_blockWord rest
    exact Or.inr ⟨0, es, b, rfl⟩
  | rotation :: rest => by
    rcases word_cases rest with ⟨n, rfl⟩ | ⟨a, es, b, rfl⟩
    · exact Or.inl ⟨n + 1, rfl⟩
    · exact Or.inr ⟨a + 1, es, b, rfl⟩

theorem withBack_cons (a b : Term Symbol) (m : Path Symbol) :
    ∀ d, withBack (.cons a b m) d = .cons a b (withBack m d)
  | none => rfl
  | some _ => rfl

theorem withBack_appendPath (q m : Path Symbol) :
    ∀ d, withBack (appendPath q m) d = appendPath q (withBack m d)
  | none => rfl
  | some r => appendPath_assoc q m r

theorem first_flowWord (t t' : Term Symbol) :
    ∀ cs : List (Option (Path Symbol)), (flowWord t t' cs).first = t
  | [] => rfl
  | _ :: _ => rfl

section Words

variable (nil : Symbol) (t : Term Symbol) (l' : List (Term Symbol))

theorem pathOfWord_rotations (n : Nat) :
    pathOfWord (gcFlows nil t l') rotation (List.replicate n rotation) =
      rotationPath nil l'.length n := by
  unfold pathOfWord
  rw [List.map_replicate, pathOf_replicate_rotation]

/-- **The path of `g C_k^(e_1) g ⋯ C_k^(e_m) g C_k^b`** is the word `g C_k^(e_1) g ⋯ C_k^(e_m) g`
of Lemma "Shared values"(1) followed by `C_k^b`. -/
theorem pathOfWord_blockWord (b : Nat) : ∀ es : List Nat,
    pathOfWord (gcFlows nil t l') flow (blockWord es b) =
      withBack (rotationWord nil t l' es) (rotationPower nil l'.length b)
  | [] => by
    cases b with
    | zero => rfl
    | succ n =>
      show Path.cons t (tuple nil l') (pathOfWord (gcFlows nil t l') rotation
        (List.replicate n rotation)) = _
      rw [pathOfWord_rotations]
      rfl
  | e :: es => by
    rw [blockWord_cons]
    cases e with
    | zero =>
      show Path.cons t (tuple nil l') (pathOfWord (gcFlows nil t l') flow (blockWord es b)) = _
      rw [pathOfWord_blockWord b es]
      exact (withBack_cons _ _ _ _).symm
    | succ n =>
      show Path.cons t (tuple nil l') (pathOfWord (gcFlows nil t l') rotation
        (List.replicate n rotation ++ flow :: blockWord es b)) = _
      rw [pathOfWord_append, pathOfWord_rotations, pathOfWord_blockWord b es]
      show _ = withBack (Path.cons t (tuple nil l')
        (appendPath (rotationPath nil l'.length n) (rotationWord nil t l' es))) _
      rw [withBack_cons, withBack_appendPath]

variable {nil t l'}

/-- **The pairs realized by `C_k^a g C_k^(e_1) g ⋯ C_k^(e_m) g C_k^b`.** -/
theorem realizes_word {j : FlowOrRotation} {js : List FlowOrRotation} {a b : Nat}
    {es : List Nat} (hw : j :: js = List.replicate a rotation ++ flow :: blockWord es b)
    (x y : Term Symbol) :
    (pathOfWord (gcFlows nil t l') j js).realizes x y ↔
      ∃ u v, optRealizes (rotationPower nil l'.length a) x u ∧
        (rotationWord nil t l' es).realizes u v ∧
          optRealizes (rotationPower nil l'.length b) v y := by
  cases a with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [pathOfWord_blockWord, realizes_withBack]
    constructor
    · rintro ⟨v, hv, hvy⟩
      exact ⟨x, v, rfl, hv, hvy⟩
    · rintro ⟨u, v, rfl, hv, hvy⟩
      exact ⟨v, hv, hvy⟩
  | succ n =>
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [pathOfWord_append, realizes_appendPath, pathOfWord_rotations, pathOfWord_blockWord]
    simp only [realizes_withBack]
    constructor
    · rintro ⟨u, hu, v, hv, hvy⟩
      exact ⟨u, v, hu, hv, hvy⟩
    · rintro ⟨u, v, hu, hv, hvy⟩
      exact ⟨u, hu, v, hv, hvy⟩

end Words

/-! ## Rotations on tuples -/

/-- The pairs `((s_1, …, s_k), (s_(r+1), …, s_k, s_1, …, s_r))` of the rotation by `r` of
`k`-tuples. -/
def Rotated (nil : Symbol) (k r : Nat) (x y : Term Symbol) : Prop :=
  ∃ L : List (Term Symbol), L.length = k ∧ x = tuple nil L ∧ y = tuple nil (L.rotate r)

variable {nil : Symbol}

theorem rotated_mod {k r : Nat} {x y : Term Symbol} :
    Rotated nil k (r % k) x y ↔ Rotated nil k r x y := by
  constructor
  · rintro ⟨L, hL, rfl, rfl⟩
    exact ⟨L, hL, rfl, by rw [← hL, List.rotate_mod]⟩
  · rintro ⟨L, hL, rfl, rfl⟩
    exact ⟨L, hL, rfl, by rw [← hL, List.rotate_mod]⟩

/-- `C_k^n` realizes the rotation by `n` of `k`-tuples. -/
theorem optRealizes_succ_iff (k n : Nat) (x y : Term Symbol) :
    optRealizes (rotationPower nil k (n + 1)) x y ↔ Rotated nil k (n + 1) x y :=
  realizes_rotationPath nil k n x y

/-- **Into a `k`-tuple, `C_k^a`, or nothing when `a = 0`, realizes the rotation by `a` modulo
`k`.** -/
theorem optRealizes_iff_rotated_left {k : Nat} (a : Nat) {x u : Term Symbol}
    (hu : ∃ L : List (Term Symbol), L.length = k ∧ u = tuple nil L) :
    optRealizes (rotationPower nil k a) x u ↔ Rotated nil k (a % k) x u := by
  rw [rotated_mod]
  cases a with
  | zero =>
    obtain ⟨L, hL, rfl⟩ := hu
    show x = tuple nil L ↔ _
    constructor
    · rintro rfl
      exact ⟨L, hL, rfl, by rw [List.rotate_zero]⟩
    · rintro ⟨L', -, rfl, h⟩
      rw [h, List.rotate_zero]
  | succ n => exact optRealizes_succ_iff k n x u

/-- **From a `k`-tuple, `C_k^b`, or nothing when `b = 0`, realizes the rotation by `b` modulo
`k`.** -/
theorem optRealizes_iff_rotated_right {k : Nat} (b : Nat) {v y : Term Symbol}
    (hv : ∃ L : List (Term Symbol), L.length = k ∧ v = tuple nil L) :
    optRealizes (rotationPower nil k b) v y ↔ Rotated nil k (b % k) v y := by
  rw [rotated_mod]
  cases b with
  | zero =>
    obtain ⟨L, hL, rfl⟩ := hv
    show tuple nil L = y ↔ _
    constructor
    · rintro rfl
      exact ⟨L, hL, rfl, by rw [List.rotate_zero]⟩
    · rintro ⟨L', -, h, rfl⟩
      rw [h, List.rotate_zero]
  | succ n => exact optRealizes_succ_iff k n v y

/-! ## At most `k + k²(N + 1)` -/

/-- The pairs realized by the middle of a word of `Q` with a `g`: those of `g` alone, or those of
`π = [t, X]`, a flow `G` of a word of `K`, and `π' = [X, t']`. -/
def MiddleRealizes (t t' X : Term Symbol) : Option (Term Symbol) → Term Symbol → Term Symbol → Prop
  | none, u, v => Instance (.pair u v) (.pair t t')
  | some G, u, v => ∃ w z, Instance (.pair u w) (.pair t X) ∧ Instance (.pair w z) G ∧
      Instance (.pair z v) (.pair X t')

/-- The pairs realized by a word of `Q` with a `g`: a rotation by `r₁`, the middle `m`, and a
rotation by `r₂`. -/
def RotatedMiddle (nil : Symbol) (k : Nat) (t t' X : Term Symbol) (r₁ : Nat)
    (m : Option (Term Symbol)) (r₂ : Nat) (x y : Term Symbol) : Prop :=
  ∃ u v, Rotated nil k r₁ x u ∧ MiddleRealizes t t' X m u v ∧ Rotated nil k r₂ v y

/-- The `k + k · k · (N + 1)` relations of the words of `Q`, for a list `M` of `N` terms. -/
def gcRelations (nil : Symbol) (k : Nat) (t t' X : Term Symbol) (M : List (Term Symbol)) :
    List (Term Symbol → Term Symbol → Prop) :=
  (List.range k).map (Rotated nil k) ++
    (List.range k).flatMap fun r₁ => (List.range k).flatMap fun r₂ =>
      (none :: M.map some).map fun m => RotatedMiddle nil k t t' X r₁ m r₂

theorem length_flatMap_of_const {α β : Type*} {f : α → List β} {c : Nat}
    (hf : ∀ x, (f x).length = c) : ∀ l : List α, (l.flatMap f).length = l.length * c
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_of_const hf l,
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_gcRelations (k : Nat) (t t' X : Term Symbol) (M : List (Term Symbol)) :
    (gcRelations nil k t t' X M).length = k + k * (k * (M.length + 1)) := by
  rw [gcRelations, List.length_append, List.length_map, List.length_range,
    length_flatMap_of_const (c := k * (M.length + 1)), List.length_range]
  intro r₁
  rw [length_flatMap_of_const (c := M.length + 1), List.length_range]
  intro r₂
  simp

variable {t X : Term Symbol} {l' : List (Term Symbol)}

/-- On the shared-value flows, the parts `π' C_k^(e_1) π, …, π' C_k^(e_m) π` realize the pairs of
the word `K_(e_1) ⋯ K_(e_m)`. -/
theorem realizes_sharedWord_iff_word {κ : Nat → Term Symbol × Term Symbol}
    (hκ : ∀ e, SharedValueFlow nil t X l' e (κ e)) (e : Nat) (es : List Nat) (u w : Term Symbol) :
    (sharedWord t (tuple nil l') X (rotationPower nil l'.length e)
        (es.map (rotationPower nil l'.length))).realizes u w ↔
      (pathOfWord κ e es).realizes u w := by
  have hκ' : ∀ e, FlowOf (sharedPart t (tuple nil l') X (rotationPower nil l'.length e))
      (κ e).1 (κ e).2 := fun e => (sharedValueFlow_iff nil t X l' e (κ e)).mp (hκ e)
  have hKs : List.Forall₂
      (fun c K => FlowOf (sharedPart t (tuple nil l') X c) K.1 K.2)
      (es.map (rotationPower nil l'.length)) (es.map κ) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun e _ => hκ' e
  exact realizes_stages hKs _ (κ e) (hκ' e) u w

/-- **At most `k + k²(N + 1)`.** Let `t` be a `k`-tuple, `k ≥ 1`, `X` hold every common variable
of `t` and `t'`, and `κ i` be the shared-value flow `K_i` for each `i < k`. If a list of `N` terms
covers the flows of the words of `K = K_0 + ⋯ + K_(k-1)`, up to renaming, then a list of
`k + k · k · (N + 1)` terms covers those of `Q = g + C_k`. -/
theorem coversWords_gcFlows
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    (ht : ∃ lt : List (Term Symbol), lt.length = l'.length ∧ t = tuple nil lt)
    (hk : 0 < l'.length) {κ : Fin l'.length → Term Symbol × Term Symbol}
    (hκ : ∀ i : Fin l'.length, SharedValueFlow nil t X l' i.val (κ i))
    {M : List (Term Symbol)} (hM : CoversWords κ M) :
    ∃ M' : List (Term Symbol),
      M'.length = l'.length + l'.length * (l'.length * (M.length + 1)) ∧
        CoversWords (gcFlows nil t l') M' := by
  rw [← length_gcRelations (nil := nil) l'.length t (tuple nil l') X M]
  refine coversWords_of_relations _ fun j js f f' hf => ?_
  let k := l'.length
  let fin : Nat → Fin k := fun e => ⟨e % k, Nat.mod_lt _ hk⟩
  have hκN : ∀ e, SharedValueFlow nil t X l' e (κ (fin e)) :=
    fun e => sharedValueFlow_mod.mp (hκ (fin e))
  have hmemRot : ∀ r < k, Rotated nil k r ∈ gcRelations nil k t (tuple nil l') X M :=
    fun r hr => List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
  have hmemWord : ∀ r₁ < k, ∀ r₂ < k, ∀ m ∈ (none :: M.map some),
      RotatedMiddle nil k t (tuple nil l') X r₁ m r₂ ∈ gcRelations nil k t (tuple nil l') X M :=
    fun r₁ h₁ r₂ h₂ m hm => List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨r₁, List.mem_range.mpr h₁, List.mem_flatMap.mpr
        ⟨r₂, List.mem_range.mpr h₂, List.mem_map.mpr ⟨m, hm, rfl⟩⟩⟩)
  rcases word_cases (j :: js) with ⟨n, hn⟩ | ⟨a, es, b, hw⟩
  · -- a power of the rotation
    cases n with
    | zero => exact absurd hn (List.cons_ne_nil _ _)
    | succ n =>
      simp only [List.replicate_succ, List.cons.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      refine ⟨Rotated nil k ((n + 1) % k), hmemRot _ (Nat.mod_lt _ hk), fun x y => ?_⟩
      rw [pathOfWord_rotations, rotated_mod]
      exact realizes_rotationPath nil k n x y
  · -- a word with a `g`
    obtain ⟨lt, hlt, rfl⟩ := ht
    have hin : ∀ u v, (rotationWord nil (tuple nil lt) l' es).realizes u v →
        (∃ L : List (Term Symbol), L.length = k ∧ u = tuple nil L) ∧
          ∃ L : List (Term Symbol), L.length = k ∧ v = tuple nil L := by
      intro u v h
      have h₁ := instance_first h
      have h₂ := instance_last h
      rw [rotationWord, first_flowWord] at h₁
      rw [rotationWord, last_flowWord] at h₂
      obtain ⟨L, hL, rfl⟩ := tuple_of_instance nil lt h₁
      obtain ⟨L', hL', rfl⟩ := tuple_of_instance nil l' h₂
      exact ⟨⟨L, hL.trans hlt, rfl⟩, L', hL', rfl⟩
    have hrel : ∀ x y, (pathOfWord (gcFlows nil (tuple nil lt) l') j js).realizes x y ↔
        ∃ u v, Rotated nil k (a % k) x u ∧ (rotationWord nil (tuple nil lt) l' es).realizes u v ∧
          Rotated nil k (b % k) v y := by
      intro x y
      rw [realizes_word hw]
      constructor
      · rintro ⟨u, v, hxu, huv, hvy⟩
        obtain ⟨hu, hv⟩ := hin u v huv
        exact ⟨u, v, (optRealizes_iff_rotated_left a hu).mp hxu, huv,
          (optRealizes_iff_rotated_right b hv).mp hvy⟩
      · rintro ⟨u, v, hxu, huv, hvy⟩
        obtain ⟨hu, hv⟩ := hin u v huv
        exact ⟨u, v, (optRealizes_iff_rotated_left a hu).mpr hxu, huv,
          (optRealizes_iff_rotated_right b hv).mpr hvy⟩
    cases es with
    | nil =>
      refine ⟨RotatedMiddle nil k (tuple nil lt) (tuple nil l') X (a % k) none (b % k),
        hmemWord _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk) _ List.mem_cons_self, fun x y => ?_⟩
      rw [hrel]
      simp only [rotationWord, List.map_nil, flowWord, realizes_one_iff]
      rfl
    | cons e es =>
      -- the middle realizes `π`, the word `K_(e_1) ⋯ K_(e_m)` of `K`, and `π'`
      have hmid : ∀ u v, (rotationWord nil (tuple nil lt) l' (e :: es)).realizes u v ↔
          ∃ w z, Instance (.pair u w) (.pair (tuple nil lt) X) ∧
            (pathOfWord κ (fin e) (es.map fin)).realizes w z ∧
              Instance (.pair z v) (.pair X (tuple nil l')) := by
        intro u v
        rw [rotationWord, List.map_cons, realizes_flowWord hX]
        have hpath : pathOfWord (fun e => κ (fin e)) e es =
            pathOfWord κ (fin e) (es.map fin) := by
          simp only [pathOfWord, List.map_map]
          rfl
        simp only [realizes_sharedWord_iff_word hκN, hpath]
      -- the word of `K` has a flow, covered by `M`
      obtain ⟨u₀, v₀, -, huv₀, -⟩ := (hrel f f').mp (realizes_of_flowOf hf)
      obtain ⟨w₀, z₀, -, hwz₀, -⟩ := (hmid u₀ v₀).mp huv₀
      obtain ⟨c, c', hc⟩ := exists_flowOf_of_realizes hwz₀
      obtain ⟨G, hG, hcG⟩ := hM _ _ c c' hc
      refine ⟨RotatedMiddle nil k (tuple nil lt) (tuple nil l') X (a % k) (some G) (b % k),
        hmemWord _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk) _
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hG)), fun x y => ?_⟩
      rw [hrel]
      have hKG : ∀ w z, (pathOfWord κ (fin e) (es.map fin)).realizes w z ↔
          Instance (.pair w z) G :=
        fun w z => (hc w z).symm.trans (instance_iff_of_variant hcG)
      simp only [RotatedMiddle, MiddleRealizes, hmid, hKG]

/-! ## At least `N` -/

/-- **At least `N`.** Let the variables of `X` be the common variables of `t` and `t'`, and `κ i`
be the shared-value flow `K_i` for each `i < k`. If a list covers the flows of the words of
`Q = g + C_k`, up to renaming, then a list as long covers those of `K = K_0 + ⋯ + K_(k-1)`. -/
theorem coversWords_shared
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    (hsub : ∀ v, ¬ Term.Absent v X → ¬ Term.Absent v t ∧ ¬ Term.Absent v (tuple nil l'))
    {κ : Fin l'.length → Term Symbol × Term Symbol}
    (hκ : ∀ i : Fin l'.length, SharedValueFlow nil t X l' i.val (κ i))
    {M' : List (Term Symbol)} (hM' : CoversWords (gcFlows nil t l') M') :
    ∃ M : List (Term Symbol), M.length = M'.length ∧ CoversWords κ M := by
  let R : Term Symbol → Term Symbol → Term Symbol → Prop := fun G' x y =>
    ∃ (i : Fin l'.length) (is : List (Fin l'.length)) (f f' : Term Symbol),
      FlowOf (rotationWord nil t l' (i.val :: is.map Fin.val)) f f' ∧
        Variant (.pair f f') G' ∧ (pathOfWord κ i is).realizes x y
  have hK : ∀ (i : Fin l'.length) (is : List (Fin l'.length)),
      List.Forall₂ (SharedValueFlow nil t X l') (i.val :: is.map Fin.val) (κ i :: is.map κ) := by
    intro i is
    refine List.Forall₂.cons (hκ i) ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun i _ => hκ i
  rw [← List.length_map (f := R)]
  refine coversWords_of_relations _ fun i is a a' ha => ?_
  obtain ⟨f, f', hF⟩ := (shared_values_defined nil hX i.val (is.map Fin.val)).mpr
    ⟨κ i, is.map κ, hK i is, a, a', ha⟩
  have hF' : FlowOf (pathOfWord (gcFlows nil t l') flow (blockWord (i.val :: is.map Fin.val) 0))
      f f' := by
    rw [pathOfWord_blockWord]
    exact hF
  obtain ⟨G', hG', hv⟩ := hM' _ _ f f' hF'
  refine ⟨R G', List.mem_map_of_mem hG', fun x y => ⟨fun h => ⟨i, is, f, f', hF, hv, h⟩, ?_⟩⟩
  rintro ⟨i₂, is₂, f₂, f₂', hF₂, hv₂, h₂⟩
  obtain ⟨a₂, a₂', ha₂⟩ := exists_flowOf_of_realizes h₂
  have hA := shared_values_injective nil hX hsub (hK i is) (hK i₂ is₂) ha ha₂ hF hF₂
    (variant_trans hv (variant_symm hv₂))
  exact (ha x y).mp ((instance_iff_of_variant hA).mpr ((ha₂ x y).mpr h₂))

/-! ## Lemma "Shared values"(3), the count -/

/-- **Lemma "Shared values"(3), the count** (RES-141, being placed in Paper IV (Resources)
Section 7.9, "Two positions per index"). Let `g = [b⁻(t), b⁺(t')]` with `t` and `t'` `k`-tuples,
`k ≥ 1`, let the variables of `X` be the common variables of `t` and `t'`, and let `κ i` be the
shared-value flow `K_i` for each `i < k`. If the flows of the words of `K = K_0 + ⋯ + K_(k-1)`
are `N` in number, up to renaming, then those of `Q = g + C_k` are `n` in number, with
`N ≤ n ≤ k + k²(N + 1)`. The lemma states the count when (H) holds; it needs only that
`K_0, …, K_(k-1)` are defined. -/
theorem shared_values_count
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    (hsub : ∀ v, ¬ Term.Absent v X → ¬ Term.Absent v t ∧ ¬ Term.Absent v (tuple nil l'))
    (ht : ∃ lt : List (Term Symbol), lt.length = l'.length ∧ t = tuple nil lt)
    (hk : 0 < l'.length) {κ : Fin l'.length → Term Symbol × Term Symbol}
    (hκ : ∀ i : Fin l'.length, SharedValueFlow nil t X l' i.val (κ i))
    {N : Nat} (hN : WordFlowsNumber κ N) :
    ∃ n, WordFlowsNumber (gcFlows nil t l') n ∧ N ≤ n ∧
      n ≤ l'.length + l'.length ^ 2 * (N + 1) := by
  classical
  obtain ⟨⟨M, hMlen, hM⟩, hNmin⟩ := hN
  obtain ⟨M', hM'len, hM'⟩ := coversWords_gcFlows hX ht hk hκ hM
  have hex : ∃ n, ∃ M'' : List (Term Symbol), M''.length = n ∧
      CoversWords (gcFlows nil t l') M'' := ⟨_, M', rfl, hM'⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun M'' h => Nat.find_min' hex ⟨M'', rfl, h⟩⟩, ?_, ?_⟩
  · obtain ⟨M'', hlen, hcov⟩ := Nat.find_spec hex
    obtain ⟨M₀, hM₀len, hM₀⟩ := coversWords_shared hX hsub hκ hcov
    exact (hNmin M₀ hM₀).trans (hM₀len.trans hlen).le
  · refine (Nat.find_min' hex ⟨M', rfl, hM'⟩).trans (le_of_eq ?_)
    rw [hM'len, hMlen, Nat.pow_two, Nat.mul_assoc]

end Matchings
end Contraction
