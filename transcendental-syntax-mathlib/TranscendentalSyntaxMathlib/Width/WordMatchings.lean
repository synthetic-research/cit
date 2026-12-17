import TranscendentalSyntax.Width.BinaryClauses.PathReading
import TranscendentalSyntaxMathlib.Width.ProgrammeWords

/-!
# Words and their matchings

Being placed in Paper IV (Resources) Section 7.9 ("Two positions per index"), before Proposition
"Route flows" (RES-130): the *path* of a route is the matching of its instances with a link from
each to the next, and "the path is solvable exactly when `E_ρ` is defined"; the *matching* of a
closed route adds the link from the last instance to the first, and "it is solvable exactly when
`E_ρ` is defined and closes". This module proves both sentences for the words of the core's
two-literal programmes `programme F`, whose clauses are `[b⁻(left), b⁺(right)]` at the positions
`0` and `1`, and links the core's reading of matchings (`ResourceInteraction.Order`, `readPath`) to
the words of `Width/ProgrammeWords.lean` (`pathOfWord`, `IsRoute`, `IsClosedRoute`,
`FlowCloses`).

* **(a) Reading a cycle** (`read_solves_iff_cycle`): for a connected matching with a closing edge,
  its equations have exactly the solutions of the path read off its order together with the
  equation of the closing link, the cycle case of the core's `read_solves_iff`.
* **(b) The path read off an order is the path of a word** (`renamed_readPath`): the core's
  `readPath` is the path of the word of the instances in order (`exists_word_of_order`), each flow
  renamed by its instance (`Renamed`). So a connected matching that is a path is solvable exactly
  when the flow of its word is defined (`solvable_iff_of_order_path`; defined meaning that the
  path has a flow, `FlowOf`, exactly when it realizes some pair, `exists_flowOf_iff_realizes`),
  and one that is a cycle exactly when the flow of its word is defined and closes
  (`solvable_iff_of_order_cycle`). Its word is a route (`isRoute_of_order`), and a closed route
  when it is a cycle (`isClosedRoute_of_order`).
* **(c) The matching of a word** (`wordMatching`): the instances of the letters, with a link from
  the positive occurrence of each to the negative occurrence of the next (the path), and, when
  closed, from the last to the first (the cycle). On a route it is a connected matching on any `A`
  that holds the symbol (`admissible_wordMatching`), the instances in order are its order
  (`order_wordMatching`), and so the path of a route is solvable exactly when the flow of the word
  is defined (`path_solvable_iff`), and the matching of a closed route exactly when that flow is
  defined and closes (`cycle_solvable_iff`).

Uses, from the core: `ResourceInteraction.Flow`, `programme`, `neg`, `pos`, `Edge`, `Order`,
`link_shape`, `neg_item`, `pos_item`, `leftArg`, `rightArg`, `leftArg_eq`, `rightArg_eq`,
`argument_leftArg`, `argument_rightArg`, `readPath`, `read_first`, `read_last`, `read_equations`,
`read_interaction_fresh`, `read_solves_iff`; `Interaction` with `Admissible`,
`Admissible.inst_lt_of_mem_links`, `Linked`, `Reaches`,
`literal_eq_some`, `mem_equations`, `mem_equations_of_mem_links`, `endpoints_nodup_iff`; `slot`,
`unslot`, `unslot_slot`; `ResourcePath.Path` with `realizes_of_solves`, `solves_of_realizes`;
`FiniteUnification.Solves`, `solves_cons_iff`; `GroundBasis.Instance`, `Variant`. From this
package: `Width/RenamingApart.lean` (`Renamed`, `realizes_of_renamed`), `Width/SharedValues.lean`
(`FlowOf`, `realizes_of_flowOf`, `exists_flowOf_of_realizes`), `Width/ClosingRotation.lean`
(`FlowCloses`, `flowCloses_congr`) and `Width/ProgrammeWords.lean` (`pathOfWord`, `Partners`,
`IsRoute`, `IsClosedRoute`, `flowCloses_iff_solvable`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis

universe u v
variable {Symbol : Type u} {ι : Type v}

/-- The flows of the clauses of the core's `programme F`, as pairs of terms. -/
def flowPairs (F : ι → ResourceInteraction.Flow Symbol) (i : ι) : Term Symbol × Term Symbol :=
  ((F i).left, (F i).right)

section Order

variable {F : ι → ResourceInteraction.Flow Symbol} {δ : TranscendentalSyntax.Interaction ι}
  {A : Symbol → Prop}

/-! ## (a) Reading a cycle -/

/-- **Reading a cycle** (the cycle case of the core's `read_solves_iff`): when the order of a
connected matching of `programme F` has the closing edge, the equations of the matching have
exactly the solutions of the path read off the order together with the equation of the link from
the last instance to the first. -/
theorem read_solves_iff_cycle {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : Edge δ (x d) (x 0)) (ρ : Nat → Term Symbol) :
    Solves (δ.equations (programme F)) ρ ↔
      Solves ((rightArg F δ (x d), leftArg F δ (x 0)) ::
        (readPath (leftArg F δ) (rightArg F δ) x 0 d).equations) ρ := by
  rw [solves_cons_iff]
  constructor
  · intro hs
    refine ⟨?_, fun q hq => ?_⟩
    · have h₁ := argument_rightArg (F := F) (h.1.1 d (Nat.le_refl _))
      have h₂ := argument_leftArg (F := F) (h.1.1 0 (Nat.zero_le _))
      rcases hc with he | he
      · exact hs _ (Interaction.mem_equations_of_mem_links he h₁ h₂)
      · exact (hs _ (Interaction.mem_equations_of_mem_links he h₂ h₁)).symm
    · obtain ⟨i, _, hi, rfl⟩ := (read_equations _ _ x 0 d q).mp hq
      have he := h.1.2.2 i (by omega)
      have h₁ := argument_rightArg (F := F) (h.1.1 i (by omega))
      have h₂ := argument_leftArg (F := F) (h.1.1 (i + 1) (by omega))
      rcases he with he | he
      · exact hs _ (Interaction.mem_equations_of_mem_links he h₁ h₂)
      · exact (hs _ (Interaction.mem_equations_of_mem_links he h₂ h₁)).symm
  · rintro ⟨hcl, hs⟩ q hq
    obtain ⟨l, hl, h₁, h₂⟩ := Interaction.mem_equations.mp hq
    have hb := ha.inst_lt_of_mem_links hl
    obtain ⟨i, hi, hei⟩ := h.2.1 l.1.inst hb.1
    obtain ⟨j, hj, hej⟩ := h.2.1 l.2.inst hb.2
    rcases link_shape ha hl with hl' | hl'
    · have he : Edge δ (x i) (x j) := Or.inl (by rwa [hei, hej, ← hl'.1, ← hl'.2])
      have ha₁ := argument_rightArg (F := F) (h.1.1 i hi)
      have ha₂ := argument_leftArg (F := F) (h.1.1 j hj)
      rw [hei, ← hl'.1, h₁] at ha₁
      rw [hej, ← hl'.2, h₂] at ha₂
      have heq : q = (rightArg F δ (x i), leftArg F δ (x j)) :=
        Prod.ext (by rw [hei]; exact Option.some.inj ha₁) (by rw [hej]; exact Option.some.inj ha₂)
      rcases h.2.2 i hi j hj he with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs q ((read_equations _ _ x 0 d q).mpr ⟨i, by omega, by omega, heq⟩)
      · rw [heq]
        exact hcl
    · have he : Edge δ (x j) (x i) := Or.inr (by rwa [hei, hej, ← hl'.1, ← hl'.2])
      have ha₁ := argument_leftArg (F := F) (h.1.1 i hi)
      have ha₂ := argument_rightArg (F := F) (h.1.1 j hj)
      rw [hei, ← hl'.1, h₁] at ha₁
      rw [hej, ← hl'.2, h₂] at ha₂
      have heq : q = (leftArg F δ (x i), rightArg F δ (x j)) :=
        Prod.ext (by rw [hei]; exact Option.some.inj ha₁) (by rw [hej]; exact Option.some.inj ha₂)
      rcases h.2.2 j hj i hi he with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rw [heq]
        exact (hs _ ((read_equations _ _ x 0 d _).mpr ⟨j, by omega, by omega, rfl⟩)).symm
      · rw [heq]
        exact hcl.symm

/-! ## (b) The path read off an order is the path of a word -/

/-- A flow and its copy for an instance are renamings of each other. -/
theorem variant_rename_slot (n : Nat) (a c : Term Symbol) :
    Variant (.pair (a.rename (slot n)) (c.rename (slot n))) (.pair a c) := by
  refine ⟨⟨fun z => .var (slot n z), rfl⟩,
    ⟨fun z => .var (((unslot z).map Prod.snd).getD 0), ?_⟩⟩
  simp only [Term.subst_pair, Term.subst_rename, unslot_slot, Option.map_some, Option.getD_some]
  exact congrArg₂ _ (Term.subst_id a) (Term.subst_id c)

/-- **The core's `readPath` is the path of the word of the instances in order, each flow renamed
by its instance.** -/
theorem renamed_readPath {x : Nat → Nat} :
    ∀ (d s : Nat) (j : ι) (js : List ι), js.length = d → δ.instances[x s]? = some j →
      (∀ k < d, δ.instances[x (s + 1 + k)]? = js[k]?) →
      Renamed (pathOfWord (flowPairs F) j js) (readPath (leftArg F δ) (rightArg F δ) x s d)
  | 0, s, j, [], _, hj, _ => by
    show Variant (.pair (leftArg F δ (x s)) (rightArg F δ (x s))) (.pair (F j).left (F j).right)
    rw [leftArg_eq hj, rightArg_eq hj]
    exact variant_rename_slot _ _ _
  | d + 1, s, j, j' :: js, hl, hj, hw => by
    have hj' : δ.instances[x (s + 1)]? = some j' := by simpa using hw 0 (by omega)
    refine ⟨?_, renamed_readPath d (s + 1) j' js (by simpa using hl) hj' fun k hk => ?_⟩
    · show Variant (.pair (leftArg F δ (x s)) (rightArg F δ (x s))) (.pair (F j).left (F j).right)
      rw [leftArg_eq hj, rightArg_eq hj]
      exact variant_rename_slot _ _ _
    · have h := hw (k + 1) (by omega)
      rw [show s + 1 + (k + 1) = s + 1 + 1 + k by omega] at h
      simpa using h

/-- The word of an order: the indices of its instances `x 0, …, x d`. -/
theorem exists_word_of_order {d : Nat} {x : Nat → Nat} (h : Order δ d x) :
    ∃ (j : ι) (js : List ι), js.length = d ∧ δ.instances[x 0]? = some j ∧
      ∀ k < d, δ.instances[x (0 + 1 + k)]? = js[k]? := by
  have hlt : ∀ k ≤ d, x k < δ.instances.length := h.1.1
  have h₀ := hlt 0 (Nat.zero_le _)
  refine ⟨δ.instances[x 0]'h₀,
    (List.range d).map fun k => δ.instances.getD (x (k + 1)) (δ.instances[x 0]'h₀),
    by simp, List.getElem?_eq_getElem _, fun k hk => ?_⟩
  rw [show 0 + 1 + k = k + 1 by omega, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt (k + 1) (by omega)),
    Option.getD_some]

theorem realizes_iff_of_renamed {p q : Path Symbol} (h : Renamed p q) :
    (∃ y z, p.realizes y z) ↔ ∃ y z, q.realizes y z :=
  exists_congr fun y => exists_congr fun z => realizes_of_renamed h y z

/-- The flow of a path is defined exactly when the path realizes some pair. -/
theorem exists_flowOf_iff_realizes (p : Path Symbol) :
    (∃ a b, FlowOf p a b) ↔ ∃ y z, p.realizes y z :=
  ⟨fun ⟨a, b, h⟩ => ⟨a, b, realizes_of_flowOf h⟩, fun ⟨_, _, h⟩ => exists_flowOf_of_realizes h⟩

/-- **A connected matching that is a path is solvable exactly when the flow of its word is
defined** (being placed in Paper IV Section 7.9: "the path is solvable exactly when `E_ρ` is
defined"). -/
theorem solvable_iff_of_order_path {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : ¬ Edge δ (x d) (x 0)) {j : ι} {js : List ι}
    (hl : js.length = d) (hj : δ.instances[x 0]? = some j)
    (hw : ∀ k < d, δ.instances[x (0 + 1 + k)]? = js[k]?) :
    δ.Solvable (programme F) ↔ ∃ a b, FlowOf (pathOfWord (flowPairs F) j js) a b := by
  rw [exists_flowOf_iff_realizes,
    realizes_iff_of_renamed (renamed_readPath (F := F) d 0 j js hl hj hw)]
  have hs := read_interaction_fresh (F := F) h
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨_, _, Path.realizes_of_solves _ ρ ((read_solves_iff h ha hc ρ).mp hρ)⟩
  · rintro ⟨y, z, hr⟩
    obtain ⟨ρ, hρ, -, -⟩ := Path.solves_of_realizes _ hs hr
    exact ⟨ρ, (read_solves_iff h ha hc ρ).mpr hρ⟩

/-- **A connected matching that is a cycle is solvable exactly when the flow of its word is
defined and closes** (being placed in Paper IV Section 7.9: the matching of a closed route "is
solvable exactly when `E_ρ` is defined and closes"). -/
theorem solvable_iff_of_order_cycle {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : Edge δ (x d) (x 0)) {j : ι} {js : List ι}
    (hl : js.length = d) (hj : δ.instances[x 0]? = some j)
    (hw : ∀ k < d, δ.instances[x (0 + 1 + k)]? = js[k]?) :
    δ.Solvable (programme F) ↔ FlowCloses (pathOfWord (flowPairs F) j js) := by
  have hr := renamed_readPath (F := F) d 0 j js hl hj hw
  rw [flowCloses_congr (realizes_of_renamed hr),
    flowCloses_iff_solvable (read_interaction_fresh (F := F) h)]
  simp only [read_first, read_last, Nat.zero_add]
  exact exists_congr fun ρ => read_solves_iff_cycle h ha hc ρ

/-- The positive occurrence of `a` and the negative occurrence of `b` are linked only when the
flow of the instance `a` ends where that of `b` may begin: an edge joins partners. -/
theorem partners_of_edge (ha : δ.Admissible (programme F) A) {a b : Nat} (he : Edge δ a b)
    {i i' : ι} (hia : δ.instances[a]? = some i) (hib : δ.instances[b]? = some i') :
    Partners (flowPairs F) i i' := by
  have hpa : δ.literal (programme F) (pos a) = some ⟨.pos, (F i).output, (F i).right⟩ :=
    Interaction.literal_eq_some.mpr (pos_item hia)
  have hnb : δ.literal (programme F) (neg b) = some ⟨.neg, (F i').input, (F i').left⟩ :=
    Interaction.literal_eq_some.mpr (neg_item hib)
  rcases he with he | he
  · obtain ⟨a', b', h₁, h₂, -, -, -, ρ, τ, hρ⟩ := ha.complementary _ he
    rw [hpa] at h₁
    rw [hnb] at h₂
    cases h₁
    cases h₂
    exact ⟨_, ⟨ρ, rfl⟩, ⟨τ, hρ.symm⟩⟩
  · obtain ⟨a', b', h₁, h₂, -, -, -, ρ, τ, hρ⟩ := ha.complementary _ he
    rw [hnb] at h₁
    rw [hpa] at h₂
    cases h₁
    cases h₂
    exact ⟨_, ⟨τ, rfl⟩, ⟨ρ, hρ⟩⟩

theorem isRoute_of_edges {x : Nat → Nat} (ha : δ.Admissible (programme F) A) :
    ∀ (d s : Nat) (j : ι) (js : List ι), js.length = d → δ.instances[x s]? = some j →
      (∀ k < d, δ.instances[x (s + 1 + k)]? = js[k]?) →
      (∀ k < d, Edge δ (x (s + k)) (x (s + k + 1))) → IsRoute (flowPairs F) j js
  | 0, _, _, [], _, _, _, _ => trivial
  | d + 1, s, j, j' :: js, hl, hj, hw, he => by
    have hj' : δ.instances[x (s + 1)]? = some j' := by simpa using hw 0 (by omega)
    refine ⟨partners_of_edge ha (by simpa using he 0 (by omega)) hj hj',
      isRoute_of_edges ha d (s + 1) j' js (by simpa using hl) hj' (fun k hk => ?_)
        (fun k hk => ?_)⟩
    · have h := hw (k + 1) (by omega)
      rw [show s + 1 + (k + 1) = s + 1 + 1 + k by omega] at h
      simpa using h
    · have h := he (k + 1) (by omega)
      rwa [show s + (k + 1) = s + 1 + k by omega] at h

/-- **The word of an ordered connected matching is a route.** -/
theorem isRoute_of_order {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) {j : ι} {js : List ι} (hl : js.length = d)
    (hj : δ.instances[x 0]? = some j) (hw : ∀ k < d, δ.instances[x (0 + 1 + k)]? = js[k]?) :
    IsRoute (flowPairs F) j js :=
  isRoute_of_edges ha d 0 j js hl hj hw fun k hk => by simpa using h.1.2.2 k hk

theorem getLast_eq_of_word {d : Nat} {x : Nat → Nat} {j : ι} {js : List ι} (hl : js.length = d)
    (hj : δ.instances[x 0]? = some j) (hw : ∀ k < d, δ.instances[x (0 + 1 + k)]? = js[k]?) :
    δ.instances[x d]? = some ((j :: js).getLast (List.cons_ne_nil j js)) := by
  cases d with
  | zero =>
    obtain rfl : js = [] := List.eq_nil_of_length_eq_zero hl
    exact hj
  | succ d =>
    rw [List.getLast_cons (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem,
      ← List.getElem?_eq_getElem]
    have h := hw d (by omega)
    rw [show 0 + 1 + d = d + 1 by omega] at h
    rw [h]
    congr 1
    omega

/-- **The word of an ordered connected matching with the closing edge is a closed route.** -/
theorem isClosedRoute_of_order {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : Edge δ (x d) (x 0)) {j : ι} {js : List ι}
    (hl : js.length = d) (hj : δ.instances[x 0]? = some j)
    (hw : ∀ k < d, δ.instances[x (0 + 1 + k)]? = js[k]?) :
    IsClosedRoute (flowPairs F) j js :=
  ⟨isRoute_of_order h ha hl hj hw, partners_of_edge ha hc (getLast_eq_of_word hl hj hw) hj⟩

end Order

/-! ## (c) The matching of a word -/

/-- The flows `E` as the clauses `[b⁻(t_i), b⁺(t'_i)]` of the core's `programme`. -/
def flowsOn (b : Symbol) (E : ι → Term Symbol × Term Symbol) (i : ι) :
    ResourceInteraction.Flow Symbol :=
  ⟨b, b, (E i).1, (E i).2⟩

@[simp] theorem flowPairs_flowsOn (b : Symbol) (E : ι → Term Symbol × Term Symbol) :
    flowPairs (flowsOn b E) = E :=
  rfl

/-- The links of the matching of a word of `n + 1` letters: from the positive occurrence of each
instance to the negative occurrence of the next, and, when `closed`, from the last to the
first. -/
def wordLinks (n : Nat) (closed : Bool) : List Link :=
  (List.range n).map (fun i => (pos i, neg (i + 1))) ++ if closed then [(pos n, neg 0)] else []

/-- **The matching of a word** `j js`: an instance of each letter, in order, with a link from the
positive occurrence of each instance to the negative occurrence of the next (the path of the
word), and, when `closed`, from the last instance to the first (the matching of a closed
route). -/
def wordMatching (j : ι) (js : List ι) (closed : Bool) : TranscendentalSyntax.Interaction ι :=
  ⟨j :: js, wordLinks js.length closed⟩

theorem mem_wordLinks {n : Nat} {closed : Bool} {l : Link} :
    l ∈ wordLinks n closed ↔
      (∃ i < n, l = (pos i, neg (i + 1))) ∨ (closed = true ∧ l = (pos n, neg 0)) := by
  cases closed <;> simp [wordLinks, eq_comm]

theorem pos_ne_neg (a b : Nat) : pos a ≠ neg b := by
  simp [pos, neg]

theorem edge_wordMatching_iff {j : ι} {js : List ι} {closed : Bool} {a b : Nat} :
    Edge (wordMatching j js closed) a b ↔
      (a < js.length ∧ b = a + 1) ∨ (closed = true ∧ a = js.length ∧ b = 0) := by
  unfold Edge Interaction.Linked
  have hn : ∀ c, ¬ (neg c, pos a) ∈ (wordMatching j js closed).links := by
    intro c hc
    rcases mem_wordLinks.mp hc with ⟨i, -, he⟩ | ⟨-, he⟩ <;>
      exact pos_ne_neg _ _ (Prod.mk.inj he).1.symm
  simp only [hn, or_false]
  show (pos a, neg b) ∈ wordLinks js.length closed ↔ _
  rw [mem_wordLinks]
  simp only [pos, neg, Prod.mk.injEq, Occurrence.mk.injEq, and_true]
  constructor
  · rintro (⟨i, hi, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩)
    · exact Or.inl ⟨hi, rfl⟩
    · exact Or.inr ⟨hc, rfl, rfl⟩
  · rintro (⟨ha, rfl⟩ | ⟨hc, rfl, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl, rfl⟩
    · exact Or.inr ⟨hc, rfl, rfl⟩

/-- **The instances of a word, in order, are the order of its matching.** -/
theorem order_wordMatching (j : ι) (js : List ι) (closed : Bool) :
    Order (wordMatching j js closed) js.length id := by
  have hlen : (wordMatching j js closed).instances.length = js.length + 1 := by
    simp [wordMatching]
  refine ⟨⟨fun i hi => by rw [hlen]; simp only [id]; omega, fun i _ j' _ he => he,
    fun i hi => edge_wordMatching_iff.mpr (Or.inl ⟨hi, rfl⟩)⟩, fun v hv => ⟨v, by omega, rfl⟩,
    fun i hi j' hj' he => ?_⟩
  rcases edge_wordMatching_iff.mp he with ⟨h₁, h₂⟩ | ⟨-, h₁, h₂⟩
  · exact Or.inl ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₁, h₂⟩

theorem wordMatching_getElem? (j : ι) (js : List ι) (closed : Bool) (k : Nat) :
    (wordMatching j js closed).instances[k]? = (j :: js)[k]? :=
  rfl

/-- The consecutive letters of a route are partners. -/
theorem partners_of_isRoute {E : ι → Term Symbol × Term Symbol} :
    ∀ {j : ι} {js : List ι}, IsRoute E j js → ∀ k (hk : k < js.length),
      Partners E ((j :: js)[k]'(by simp; omega)) ((j :: js)[k + 1]'(by simp; omega))
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, _ :: _, h, 0, _ => h.1
  | _, _ :: _, h, k + 1, hk => partners_of_isRoute h.2 k (by simp at hk; omega)

theorem complementary_of_partners {E : ι → Term Symbol × Term Symbol} {b : Symbol} {i i' : ι}
    (h : Partners E i i') :
    Literal.Complementary ⟨.pos, b, (E i).2⟩ ⟨.neg, b, (E i').1⟩ := by
  obtain ⟨_, ⟨ρ, hρ⟩, ⟨τ, hτ⟩⟩ := h
  exact ⟨by simp, rfl, ρ, τ, hρ.trans hτ.symm⟩

/-- **The matching of a route is a connected matching**, on any set of symbols that holds `b`;
with the link from the last instance to the first when the route is closed. -/
theorem admissible_wordMatching {E : ι → Term Symbol × Term Symbol} {b : Symbol}
    {A : Symbol → Prop} (hb : A b) {j : ι} {js : List ι} {closed : Bool} (hr : IsRoute E j js)
    (hc : closed = true → Partners E ((j :: js).getLast (List.cons_ne_nil j js)) j) :
    (wordMatching j js closed).Admissible (programme (flowsOn b E)) A := by
  have hlen : (wordMatching j js closed).instances.length = js.length + 1 := by
    simp [wordMatching]
  have hlit : ∀ k (hk : k < js.length + 1),
      (wordMatching j js closed).literal (programme (flowsOn b E)) (pos k) =
        some ⟨.pos, b, (E ((j :: js)[k]'(by simpa using hk))).2⟩ ∧
      (wordMatching j js closed).literal (programme (flowsOn b E)) (neg k) =
        some ⟨.neg, b, (E ((j :: js)[k]'(by simpa using hk))).1⟩ := by
    intro k hk
    have hk' : (wordMatching j js closed).instances[k]? = some ((j :: js)[k]'(by simpa using hk)) :=
      List.getElem?_eq_getElem _
    exact ⟨Interaction.literal_eq_some.mpr (pos_item hk'),
      Interaction.literal_eq_some.mpr (neg_item hk')⟩
  refine ⟨by simp [wordMatching], fun l hl => ?_, ?_, fun n hn => ?_⟩
  · rcases mem_wordLinks.mp hl with ⟨i, hi, rfl⟩ | ⟨hcl, rfl⟩
    · exact ⟨_, _, (hlit i (by omega)).1, (hlit (i + 1) (by omega)).2, hb,
        complementary_of_partners (partners_of_isRoute hr i hi)⟩
    · refine ⟨_, _, (hlit js.length (by omega)).1, (hlit 0 (by omega)).2, hb,
        complementary_of_partners ?_⟩
      have h := hc hcl
      rwa [List.getLast_eq_getElem] at h
  · rw [Interaction.endpoints_nodup_iff]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases mem_wordLinks.mp hl with ⟨i, -, rfl⟩ | ⟨-, rfl⟩ <;> exact pos_ne_neg _ _
    · show (wordLinks js.length closed).Pairwise _
      unfold wordLinks
      rw [List.pairwise_append, List.pairwise_map]
      refine ⟨(List.pairwise_lt_range).imp fun hij => ?_, ?_, ?_⟩
      · simp only [pos, neg, ne_eq, Occurrence.mk.injEq, and_true]
        omega
      · cases closed <;> simp
      · intro l hl l' hl'
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        cases closed
        · simp at hl'
        · simp only [List.mem_range, ite_true, List.mem_singleton] at hi hl'
          subst hl'
          simp only [pos, neg, ne_eq, Occurrence.mk.injEq]
          omega
  · rw [hlen] at hn
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      exact .tail (ih (by omega))
        ⟨(pos n, neg (n + 1)), mem_wordLinks.mpr (Or.inl ⟨n, by omega, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩

theorem word_of_wordMatching (j : ι) (js : List ι) (closed : Bool) :
    ∀ k < js.length, (wordMatching j js closed).instances[id (0 + 1 + k)]? = js[k]? := by
  intro k _
  simp [wordMatching, Nat.add_comm 1 k]

/-- **The path of a route is solvable exactly when the flow of its word is defined** (being placed
in Paper IV Section 7.9, before Proposition "Route flows"). -/
theorem path_solvable_iff {E : ι → Term Symbol × Term Symbol} {b : Symbol} {A : Symbol → Prop}
    (hb : A b) {j : ι} {js : List ι} (hr : IsRoute E j js) :
    (wordMatching j js false).Solvable (programme (flowsOn b E)) ↔
      ∃ a a', FlowOf (pathOfWord E j js) a a' := by
  have h := solvable_iff_of_order_path (order_wordMatching j js false)
    (admissible_wordMatching hb hr (A := A) (fun h => absurd h Bool.false_ne_true))
    (fun he => by simpa using edge_wordMatching_iff.mp he) rfl rfl
    (word_of_wordMatching j js false)
  simpa using h

/-- **The matching of a closed route is solvable exactly when the flow of its word is defined and
closes** (being placed in Paper IV Section 7.9, before Proposition "Route flows"). -/
theorem cycle_solvable_iff {E : ι → Term Symbol × Term Symbol} {b : Symbol} {A : Symbol → Prop}
    (hb : A b) {j : ι} {js : List ι} (hr : IsClosedRoute E j js) :
    (wordMatching j js true).Solvable (programme (flowsOn b E)) ↔
      FlowCloses (pathOfWord E j js) := by
  have h := solvable_iff_of_order_cycle (order_wordMatching j js true)
    (admissible_wordMatching hb hr.1 (A := A) fun _ => hr.2)
    (edge_wordMatching_iff.mpr (Or.inr ⟨rfl, rfl, rfl⟩)) rfl rfl
    (word_of_wordMatching j js true)
  simpa using h

end GradedFlows
end Contraction
