import TranscendentalSyntaxMathlib.Width.PathValues

/-!
# The values of a connected matching, read off its order

Being placed in Paper IV (Resources) Section 7.9 ("Two positions per index"), the proof of
Proposition "Route flows"(1) (RES-130) bounds the values that a principal unifier of a matching
gives to the arguments of its instances, when each index has two positions. A connected matching
of the core's two-literal programme `programme F` has an order (the core's `Order`): its
instances `x 0, …, x d`, each linked to the next, and, when it is a cycle, the last to the first.
This module bounds the values on such a matching by the flows of the paths read off its order
(the core's `readPath`), with the facts of `Width/PathValues.lean`:

* **A cycle read from any of its instances** (`rotateOrder`, `order_rotate`): turned to begin at
  its `k`-th instance, the order of a cycle is an order with the closing edge. The placed proof:
  "the rotation `s_i ⋯ s_n s_1 ⋯ s_(i-1)` is a closed route with the matching `Γ`".
* **The values on a cycle** (`cycle_values_le`): under a principal unifier of a cycle, the first
  argument of the instance at which the order begins takes the common value of the two arguments
  of the flow of the path, read from that instance; so every argument takes a value of height at
  most the number of pairs of the arguments of the flows of the paths read from the instances. As
  placed, "every argument on `R` of an instance of `Γ` is at the first position of its step, or
  is linked to the argument at the first position of the next step, with the same value".
* **The values on a path** (`path_values_le_of_links`, `path_values_le`): under a principal
  unifier of a path, the two ends take values no higher than the arguments of the flow of the
  path, and the value at each link is bounded by the flows of the parts before and after it
  (`readPath_split`): by any bound that a property of their two arguments at the link gives
  (`path_values_le_of_links`), such as the number of their pairs (`path_values_le`).

Uses, from the core: `ResourceInteraction.programme`, `Edge`, `Order`, `leftArg`, `rightArg`,
`readPath`, `read_first`, `read_last`, `read_equations`, `read_interaction_fresh`,
`read_solves_iff`; `ResourcePath.Path` with `first` and `freshScopes`;
`Interaction.Admissible`; `FiniteUnification.Solves`, `solves_cons_iff`,
`Principal`; `ProtectedFork.height`. From this package: `Width/WordMatchings.lean`
(`read_solves_iff_cycle`), `Width/SharedValues.lean` (`FlowOf`, `exists_flowOf_of_realizes`),
`Width/DisjointFlows.lean` (`appendPath`, `realizes_appendPath`), `Width/PathValues.lean`
(`height_first_of_closing`, `height_ends_le`, `height_link_le`) and
`Unification/UnifierHeight.lean` (`pairNodes`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  ProtectedFork

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Splitting a path read off an order -/

theorem readPath_split (l r : Nat → Term Symbol) (x : Nat → Nat) :
    ∀ (a s c : Nat), readPath l r x s (a + 1 + c) =
      appendPath (readPath l r x s a) (readPath l r x (s + a + 1) c)
  | 0, s, c => by
    rw [show 0 + 1 + c = c + 1 by omega, show s + 0 + 1 = s + 1 by omega]
    rfl
  | a + 1, s, c => by
    rw [show a + 1 + 1 + c = (a + 1 + c) + 1 by omega,
      show s + (a + 1) + 1 = s + 1 + a + 1 by omega]
    change Path.cons (l (x s)) (r (x s)) (readPath l r x (s + 1) (a + 1 + c)) =
      Path.cons (l (x s)) (r (x s))
        (appendPath (readPath l r x (s + 1) a) (readPath l r x (s + 1 + a + 1) c))
    rw [readPath_split l r x a (s + 1) c]

/-! ## Turning the order of a cycle -/

/-- The order of a cycle read from its `k`-th instance on. -/
def rotateOrder (d k : Nat) (x : Nat → Nat) (i : Nat) : Nat :=
  if i + k ≤ d then x (i + k) else x (i + k - (d + 1))

theorem rotateOrder_zero {d k : Nat} {x : Nat → Nat} (hk : k ≤ d) :
    rotateOrder d k x 0 = x k := by
  simp [rotateOrder, hk]

variable {F : ι → ResourceInteraction.Flow Symbol} {δ : TranscendentalSyntax.Interaction ι}

theorem rotateOrder_eq {d k : Nat} (x : Nat → Nat) {i : Nat} (hi : i ≤ d) (hk : k ≤ d) :
    ∃ a ≤ d, rotateOrder d k x i = x a ∧ (a = i + k ∨ a + (d + 1) = i + k) := by
  unfold rotateOrder
  split
  · exact ⟨i + k, by omega, rfl, Or.inl rfl⟩
  · exact ⟨i + k - (d + 1), by omega, rfl, Or.inr (by omega)⟩

/-- **A cycle read from any of its instances**: the order turned to begin at its `k`-th
instance is an order of the matching, with the closing edge. -/
theorem order_rotate {d : Nat} {x : Nat → Nat} (h : Order δ d x) (hc : Edge δ (x d) (x 0))
    {k : Nat} (hk : k ≤ d) :
    Order δ d (rotateOrder d k x) ∧ Edge δ (rotateOrder d k x d) (rotateOrder d k x 0) := by
  obtain ⟨⟨hlt, hinj, hedge⟩, hin, hcl⟩ := h
  have hstep : ∀ i < d + 1, ∀ a c, a ≤ d → c ≤ d → (a = i + k ∨ a + (d + 1) = i + k) →
      (c = i + 1 + k ∨ c + (d + 1) = i + 1 + k) → Edge δ (x a) (x c) := by
    intro i hi a c ha hc' hai hci
    by_cases had : a = d
    · have hc0 : c = 0 := by omega
      rw [had, hc0]
      exact hc
    · have hca : c = a + 1 := by omega
      rw [hca]
      exact hedge a (by omega)
  refine ⟨⟨⟨fun i hi => ?_, fun i hi j hj he => ?_, fun i hi => ?_⟩, fun v hv => ?_,
    fun i hi j hj he => ?_⟩, ?_⟩
  · obtain ⟨a, ha, hea, -⟩ := rotateOrder_eq x hi hk
    rw [hea]
    exact hlt a ha
  · obtain ⟨a, ha, hea, hai⟩ := rotateOrder_eq x hi hk
    obtain ⟨c, hc', hec, hcj⟩ := rotateOrder_eq x hj hk
    rw [hea, hec] at he
    have := hinj a ha c hc' he
    omega
  · obtain ⟨a, ha, hea, hai⟩ := rotateOrder_eq x (Nat.le_of_lt hi) hk
    obtain ⟨c, hc', hec, hci⟩ := rotateOrder_eq x (Nat.succ_le_of_lt hi) hk
    rw [hea, hec]
    exact hstep i (by omega) a c ha hc' hai hci
  · obtain ⟨a, ha, hxa⟩ := hin v hv
    by_cases hak : k ≤ a
    · refine ⟨a - k, by omega, ?_⟩
      unfold rotateOrder
      rw [ite_eq_left (by omega), Nat.sub_add_cancel hak]
      exact hxa
    · refine ⟨a + (d + 1) - k, by omega, ?_⟩
      unfold rotateOrder
      rw [ite_eq_right (by omega), show a + (d + 1) - k + k - (d + 1) = a by omega]
      exact hxa
  · obtain ⟨a, ha, hea, hai⟩ := rotateOrder_eq x hi hk
    obtain ⟨c, hc', hec, hcj⟩ := rotateOrder_eq x hj hk
    rw [hea, hec] at he
    rcases hcl a ha c hc' he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  · obtain ⟨a, ha, hea, hai⟩ := rotateOrder_eq x (Nat.le_refl d) hk
    obtain ⟨c, hc', hec, hci⟩ := rotateOrder_eq x (Nat.zero_le d) hk
    rw [hea, hec]
    exact hstep d (by omega) a c ha hc' hai (by omega)

/-! ## The values on a cycle and on a path -/

/-- **The values on a cycle** (being placed in Paper IV Section 7.9, proof of Proposition "Route
flows"(1), RES-130). Let a connected matching of the two-literal programme `programme F` have an
order with the closing edge, and let `K` bound the number of pairs of the two arguments of the
flow of the path read off the order turned to begin at any instance. Under a principal unifier of
the matching, every argument of every instance takes a value of height at most `K`. -/
theorem cycle_values_le {A : Symbol → Prop} {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : Edge δ (x d) (x 0)) {θ : Nat → Term Symbol}
    (hθ : Principal (δ.equations (programme F)) θ) {K : Nat}
    (hK : ∀ x', Order δ d x' → Edge δ (x' d) (x' 0) → ∀ u u',
      FlowOf (readPath (leftArg F δ) (rightArg F δ) x' 0 d) u u' →
        (Unifiers.pairNodes u).length + (Unifiers.pairNodes u').length ≤ K) :
    ∀ k ≤ d, height ((leftArg F δ (x k)).subst θ) ≤ K ∧
      height ((rightArg F δ (x k)).subst θ) ≤ K := by
  have hleft : ∀ k ≤ d, height ((leftArg F δ (x k)).subst θ) ≤ K := by
    intro k hk
    obtain ⟨h', hc'⟩ := order_rotate h hc hk
    have hsolv := read_solves_iff_cycle h' ha hc'
    have hfl : (readPath (leftArg F δ) (rightArg F δ) (rotateOrder d k x) 0 d).last =
        rightArg F δ (rotateOrder d k x d) := by simp
    have hff : (readPath (leftArg F δ) (rightArg F δ) (rotateOrder d k x) 0 d).first =
        leftArg F δ (rotateOrder d k x 0) := by simp
    have hp : Principal (((readPath (leftArg F δ) (rightArg F δ) (rotateOrder d k x) 0 d).last,
        (readPath (leftArg F δ) (rightArg F δ) (rotateOrder d k x) 0 d).first) ::
          (readPath (leftArg F δ) (rightArg F δ) (rotateOrder d k x) 0 d).equations) θ := by
      rw [hfl, hff]
      exact ⟨(hsolv θ).mp hθ.1, fun ρ hρ => hθ.2 ρ ((hsolv ρ).mpr hρ)⟩
    have hs := read_interaction_fresh (F := F) h'
    obtain ⟨u, u', hf⟩ := exists_flowOf_of_realizes
      (Path.realizes_of_solves _ θ ((solves_cons_iff _ _ _ θ).mp hp.1).2)
    have h₁ := height_first_of_closing hs hp hf
    rw [hff, rotateOrder_zero hk] at h₁
    exact h₁.trans (hK _ h' hc' u u' hf)
  intro k hk
  refine ⟨hleft k hk, ?_⟩
  obtain ⟨hcl, hpath⟩ := (solves_cons_iff _ _ _ θ).mp ((read_solves_iff_cycle h ha hc θ).mp hθ.1)
  rcases Nat.lt_or_ge k d with hkd | hkd
  · have he : (rightArg F δ (x k), leftArg F δ (x (k + 1))) ∈
        (readPath (leftArg F δ) (rightArg F δ) x 0 d).equations :=
      (read_equations _ _ x 0 d _).mpr ⟨k, Nat.zero_le _, by omega, rfl⟩
    have he' := hpath _ he
    dsimp only at he'
    rw [he']
    exact hleft (k + 1) (by omega)
  · have hkd' : k = d := by omega
    rw [hkd', hcl]
    exact hleft 0 (Nat.zero_le _)

/-- **The values on a path, with a bound at each link** (being placed in Paper IV Section 7.9,
proofs of Proposition "Route flows"(1), RES-130, and of Theorem "Shift-graded clauses"(2),
RES-139). Let a connected matching of `programme F` have an order without the closing edge; let
the arguments of the flow of the path read off the order have height at most `K`; and let a
property `B` of the right argument `b` of a flow of a path `q` and the left argument `c` of a flow
of a path `r` bound by `K` the value at the link of `q` followed by `r`, under a principal unifier,
with fresh scopes (`hlink`). If, at each link of the order, the right argument of the flow of the
part before it and the left argument of the flow of the part after it have the property `B`, then
under a principal unifier of the matching every argument of every instance takes a value of
height at most `K`. -/
theorem path_values_le_of_links {A : Symbol → Prop} {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hnc : ¬ Edge δ (x d) (x 0)) {θ : Nat → Term Symbol}
    (hθ : Principal (δ.equations (programme F)) θ) {K : Nat}
    (B : Term Symbol → Term Symbol → Prop)
    (hlink : ∀ (q r : Path Symbol) (ρ : Nat → Term Symbol) (a b c e : Term Symbol),
      (appendPath q r).freshScopes → Principal (appendPath q r).equations ρ → FlowOf q a b →
        FlowOf r c e → B b c → height (r.first.subst ρ) ≤ K)
    (hends : ∀ u u', FlowOf (readPath (leftArg F δ) (rightArg F δ) x 0 d) u u' →
      height u ≤ K ∧ height u' ≤ K)
    (hlinks : ∀ k < d, ∀ a b c e, FlowOf (readPath (leftArg F δ) (rightArg F δ) x 0 k) a b →
      FlowOf (readPath (leftArg F δ) (rightArg F δ) x (k + 1) (d - k - 1)) c e → B b c) :
    ∀ k ≤ d, height ((leftArg F δ (x k)).subst θ) ≤ K ∧
      height ((rightArg F δ (x k)).subst θ) ≤ K := by
  have hsolv := read_solves_iff h ha hnc
  have hp : Principal (readPath (leftArg F δ) (rightArg F δ) x 0 d).equations θ :=
    ⟨(hsolv θ).mp hθ.1, fun ρ hρ => hθ.2 ρ ((hsolv ρ).mpr hρ)⟩
  have hs := read_interaction_fresh (F := F) h
  obtain ⟨u, u', hf⟩ := exists_flowOf_of_realizes (Path.realizes_of_solves _ θ hp.1)
  obtain ⟨hu, hu'⟩ := hends u u' hf
  obtain ⟨he₁, he₂⟩ := height_ends_le hs hp hf
  simp only [read_first, read_last, Nat.zero_add] at he₁ he₂
  have hleft : ∀ k, k + 1 ≤ d → height ((leftArg F δ (x (k + 1))).subst θ) ≤ K := by
    intro k hk
    have hsplit := readPath_split (leftArg F δ) (rightArg F δ) x k 0 (d - k - 1)
    rw [show k + 1 + (d - k - 1) = d by omega, show 0 + k + 1 = k + 1 by omega] at hsplit
    rw [hsplit] at hp hs
    obtain ⟨w, hq, hr⟩ := (realizes_appendPath _ _ _ _).mp (Path.realizes_of_solves _ θ hp.1)
    obtain ⟨a, b, hab⟩ := exists_flowOf_of_realizes hq
    obtain ⟨c, e, hce⟩ := exists_flowOf_of_realizes hr
    have hl := hlink _ _ θ a b c e hs hp hab hce (hlinks k (by omega) a b c e hab hce)
    rwa [read_first] at hl
  intro k hk
  constructor
  · cases k with
    | zero => exact he₁.trans hu
    | succ k => exact hleft k hk
  · rcases Nat.lt_or_ge k d with hkd | hkd
    · have he : (rightArg F δ (x k), leftArg F δ (x (k + 1))) ∈
          (readPath (leftArg F δ) (rightArg F δ) x 0 d).equations :=
        (read_equations _ _ x 0 d _).mpr ⟨k, Nat.zero_le _, by omega, rfl⟩
      have he' := hp.1 _ he
      dsimp only at he'
      rw [he']
      exact hleft k hkd
    · have hkd' : k = d := by omega
      rw [hkd']
      exact he₂.trans hu'

/-- **The values on a path** (being placed in Paper IV Section 7.9, proof of Proposition "Route
flows"(1), RES-130). Let a connected matching of `programme F` have an order without the closing
edge; let the arguments of the flow of the path read off the order have height at most `K`, and,
at each link, the right argument of the flow of the part before it and the left argument of the
flow of the part after it have at most `K` pairs together. Under a principal unifier of the
matching, every argument of every instance takes a value of height at most `K`
(`path_values_le_of_links`, with `height_link_le` at the links). -/
theorem path_values_le {A : Symbol → Prop} {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hnc : ¬ Edge δ (x d) (x 0)) {θ : Nat → Term Symbol}
    (hθ : Principal (δ.equations (programme F)) θ) {K : Nat}
    (hends : ∀ u u', FlowOf (readPath (leftArg F δ) (rightArg F δ) x 0 d) u u' →
      height u ≤ K ∧ height u' ≤ K)
    (hlinks : ∀ k < d, ∀ a b c e, FlowOf (readPath (leftArg F δ) (rightArg F δ) x 0 k) a b →
      FlowOf (readPath (leftArg F δ) (rightArg F δ) x (k + 1) (d - k - 1)) c e →
        (Unifiers.pairNodes b).length + (Unifiers.pairNodes c).length ≤ K) :
    ∀ k ≤ d, height ((leftArg F δ (x k)).subst θ) ≤ K ∧
      height ((rightArg F δ (x k)).subst θ) ≤ K :=
  path_values_le_of_links h ha hnc hθ
    (fun b c => (Unifiers.pairNodes b).length + (Unifiers.pairNodes c).length ≤ K)
    (fun _ _ _ _ _ _ _ hs hp hab hce hB => (height_link_le hs hp hab hce).trans hB) hends hlinks

/-! ## The words read off an order -/

/-- The word read off an order from its `s`-th instance, with `e` letters after the first. -/
theorem exists_word_from {d : Nat} {x : Nat → Nat} (h : Order δ d x) {s e : Nat}
    (hse : s + e ≤ d) :
    ∃ (j : ι) (js : List ι), js.length = e ∧ δ.instances[x s]? = some j ∧
      ∀ k < e, δ.instances[x (s + 1 + k)]? = js[k]? := by
  have hlt : ∀ k ≤ d, x k < δ.instances.length := h.1.1
  have h₀ := hlt s (by omega)
  refine ⟨δ.instances[x s]'h₀,
    (List.range e).map fun k => δ.instances.getD (x (s + 1 + k)) (δ.instances[x s]'h₀),
    by simp, List.getElem?_eq_getElem _, fun k hk => ?_⟩
  rw [List.getElem?_map, List.getElem?_range hk, Option.map_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt (s + 1 + k) (by omega)),
    Option.getD_some]

/-- **The paths read off an order are paths of routes**: the part of the order from its `s`-th
instance, `e` steps long, is a renaming of the path of a route, whose letters are instances of
the matching. -/
theorem route_of_read {Pos : ι → Prop} {A : Symbol → Prop}
    (hpos : ∀ (n : Nat) i, δ.instances[n]? = some i → Pos i) (ha : δ.Admissible (programme F) A)
    {d : Nat} {x : Nat → Nat} (h : Order δ d x) {s e : Nat} (hse : s + e ≤ d) {c c' : Term Symbol}
    (hf : FlowOf (readPath (leftArg F δ) (rightArg F δ) x s e) c c') :
    ∃ (j : ι) (js : List ι), Pos j ∧ (∀ j' ∈ js, Pos j') ∧ IsRoute (flowPairs F) j js ∧
      FlowOf (pathOfWord (flowPairs F) j js) c c' := by
  obtain ⟨j, js, hl, hj, hw⟩ := exists_word_from h hse
  have hr := renamed_readPath (F := F) e s j js hl hj hw
  refine ⟨j, js, hpos _ _ hj, fun j' hj' => ?_,
    isRoute_of_edges ha e s j js hl hj hw fun k hk => h.1.2.2 (s + k) (by omega),
    fun y z => (hf y z).trans (realizes_of_renamed hr y z).symm⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hj'
  have hke : k < e := hl ▸ (List.getElem?_eq_some_iff.mp hk).1
  exact hpos _ _ (by rw [hw k hke]; exact hk)

/-- **The path read off the order of a cycle is the path of a closed route.** -/
theorem closedRoute_of_read {Pos : ι → Prop} {A : Symbol → Prop}
    (hpos : ∀ (n : Nat) i, δ.instances[n]? = some i → Pos i)
    (ha : δ.Admissible (programme F) A) {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (hc : Edge δ (x d) (x 0)) {c c' : Term Symbol}
    (hf : FlowOf (readPath (leftArg F δ) (rightArg F δ) x 0 d) c c') :
    ∃ (j : ι) (js : List ι), Pos j ∧ (∀ j' ∈ js, Pos j') ∧ IsClosedRoute (flowPairs F) j js ∧
      FlowOf (pathOfWord (flowPairs F) j js) c c' := by
  obtain ⟨j, js, hl, hj, hw⟩ := exists_word_of_order h
  have hr := renamed_readPath (F := F) d 0 j js hl hj hw
  refine ⟨j, js, hpos _ _ hj, fun j' hj' => ?_, isClosedRoute_of_order h ha hc hl hj hw,
    fun y z => (hf y z).trans (realizes_of_renamed hr y z).symm⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hj'
  have hkd : k < d := hl ▸ (List.getElem?_eq_some_iff.mp hk).1
  exact hpos _ _ (by rw [hw k hkd]; exact hk)

/-- **A cycle closes at its last instance**: when the positive occurrence of the last instance of
an order is linked, the order has the closing edge. -/
theorem closing_of_linked {A : Symbol → Prop} {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hl : pos (x d) ∈ δ.endpoints) :
    Edge δ (x d) (x 0) := by
  simp only [Interaction.endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  obtain ⟨l, hlk, hl'⟩ := hl
  have hm : ∃ m, Edge δ (x d) m := by
    rcases link_shape ha hlk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases hl' with hl' | hl'
      · refine ⟨l.2.inst, Or.inl ?_⟩
        have hl'' : l = (pos (x d), neg l.2.inst) := Prod.ext hl'.symm h₂
        rw [← hl'']
        exact hlk
      · exact absurd (hl'.trans h₂) (pos_ne_neg _ _)
    · rcases hl' with hl' | hl'
      · exact absurd (hl'.trans h₁) (pos_ne_neg _ _)
      · refine ⟨l.1.inst, Or.inr ?_⟩
        have hl'' : l = (neg l.1.inst, pos (x d)) := Prod.ext h₁ hl'.symm
        rw [← hl'']
        exact hlk
  obtain ⟨m, hm⟩ := hm
  obtain ⟨i', hi', rfl⟩ := h.2.1 m (edge_bound ha hm).2
  rcases h.2.2 d (Nat.le_refl d) i' hi' hm with ⟨hd, -⟩ | ⟨-, hi0⟩
  · omega
  · rw [hi0] at hm
    exact hm

end GradedFlows
end Contraction
