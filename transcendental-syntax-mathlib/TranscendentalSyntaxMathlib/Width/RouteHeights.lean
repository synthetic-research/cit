import TranscendentalSyntaxMathlib.Width.OrderValues
import TranscendentalSyntaxMathlib.Width.RouteRelations

/-!
# Uniform height and the flows of closed routes

Proposition "Route flows"(1) (RES-130, being placed in Paper IV (Resources) Section 7.9, "Two
positions per index"): let `P` satisfy (H) on `R`. Then `P` has uniform height `UH` on `R`
(Definition 7.2, RES-072, of Paper IV at main 1bc4e5e9) exactly when the flows of its closed
routes are finitely many, up to renaming; and if their arguments have sizes at most `m`, every
matching whose graph is a cycle has a ground unifier within height `2m - 1`. This module proves
it for the one-symbol programmes of `Width/RouteFlows.lean`, with finitely many indices, and with
the bound `m - 1` in place of `2m - 1`:

* **From `H_d`** (`OneSymbol.route_flows_height_le`, `OneSymbol.route_flows_cover_of_height`):
  under `H_d`, the two arguments of the flow of every route have height at most `d`, so the flows
  of the routes, closed or not, are finitely many, up to renaming. The path of a route realizes
  the values that a ground unifier of the matching of the route gives to its two ends.
* **Cycles** (`OneSymbol.cycle_height_le`): when the flows of the closed routes have arguments of
  at most `m` nodes, every connected matching that links every position on `R` of its instances
  (its graph is a cycle) has a ground unifier under which every argument on `R` has height at
  most `m - 1`. The unifier is a principal one, made ground (`OneSymbol.ground_of_values`); the
  values are read off the order of the cycle, turned to begin at each instance
  (`Width/OrderValues.lean`).
* **Connected matchings** (`OneSymbol.connected_height_le`): a cycle as above, and a path with
  the flows of its routes in place of those of closed routes; at each link of a path, the value
  is bounded by the flows of the two routes on either side of it.
* **Components** (`satisfiesHeight_of_connected`): `H_d` needs only the connected matchings, as
  their ground unifiers glue (as in `solvable_of_components`, `Width/MatchingComponents.lean`).
* **The proposition** (`OneSymbol.uniformHeight_iff`): with the finiteness of the flows of all
  the routes from that of the closed ones (`route_flows_cover`, `Width/RouteRelations.lean`).
* **An explicit `d`** (`OneSymbol.satisfiesHeight_of_route_heights`): when the flows of the
  routes have arguments of height at most `H`, the programme satisfies `H_d` for
  `d = max hgt(P) (2^(H+1) - 2)`. This is the last step of the proof of Theorem "Shift-graded
  clauses"(1) (RES-139, being placed in Paper IV Section 7.9), "`d` from the sizes of the
  unifications that make up a matching"; with `H = h + cν` it gives at most `2^(h+cν+1)`, half
  the placed `2^(h+cν+2)`.

Uses, from the core: `ResourceInteraction.programme`, `Edge`, `Order`, `order_exists`, `leftArg`,
`rightArg`, `leftArg_eq`, `rightArg_eq`, `neg_item`, `pos_item`, `readPath`, `read_first`,
`read_last`, `read_solves_iff`; `Interaction.Admissible`, `literal_eq_some`, `item_eq_some`,
`moveOccurrence_of_some`, `solves_equations_iff`, `inst_lt_of_literal_eq_some`, `Reaches`;
`slot`, `unslot`, `renameSlots`; `ResourceClosure.principal_exists`; `FiniteUnification.Solves`,
`Principal`; `ResourceAlphabet.Over`, `finite_variants`, `enumerate`; `ProtectedFork.height`;
`ResourceOverlay.nodes`, `nodes_le_subst`; `GroundBasis.Instance`, `Variant`;
`Term.subst_comp`, `Term.subst_rename`. From this package: `Width/Matchings.lean`
(`IsMatching`, `Connected`, `SatisfiesH`, `SatisfiesHeight`, `UniformHeight`, `hgt`,
`height_le_hgt`), `Width/MatchingComponents.lean` (`restrict`, `isMatching_restrict`,
`connected_restrict`, `solvesOn_of_restrict`, `literal_restrict`), `Width/RouteFlows.lean`
(`OneSymbol`, `toTwo`, `fromTwo` and their lemmas), `Width/WordMatchings.lean`
(`wordMatching`), `Width/GradedFiniteness.lean` (`nodes_pair_le`), `Width/PathValues.lean`
(`over_of_flowOf`), `Width/OrderValues.lean`, `Width/RouteRelations.lean` and
`Unification/UnifierHeight.lean` (`pairNodes`, `nodes_eq_pairs`, `height_le_pairs`,
`height_subst_symbol`, `absent_subst_symbol`) and `Width/Potential.lean` (`nodes_add_one_le_pow`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  ProtectedFork ResourceAlphabet ResourceOverlay GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Counting pairs -/

/-- An instance has at least the pairs of the term it is an instance of. -/
theorem length_pairNodes_le_of_instance {s t : Term Symbol} (h : Instance s t) :
    (Unifiers.pairNodes t).length ≤ (Unifiers.pairNodes s).length := by
  obtain ⟨ρ, rfl⟩ := h
  have h₁ := nodes_le_subst ρ t
  rw [Unifiers.nodes_eq_pairs, Unifiers.nodes_eq_pairs] at h₁
  omega

/-- Renamings have the same number of pairs. -/
theorem length_pairNodes_of_variant {s t : Term Symbol} (h : Variant s t) :
    (Unifiers.pairNodes s).length = (Unifiers.pairNodes t).length :=
  Nat.le_antisymm (length_pairNodes_le_of_instance h.2) (length_pairNodes_le_of_instance h.1)

/-- The pairs of the two arguments of a flow, bounded by those of a renaming of the flow. -/
theorem pairs_le_of_variant {a a' G : Term Symbol} (h : Variant (.pair a a') G) {K : Nat}
    (hK : (Unifiers.pairNodes G).length ≤ K) :
    (Unifiers.pairNodes a).length + (Unifiers.pairNodes a').length ≤ K := by
  have h₁ := length_pairNodes_of_variant h
  simp only [Unifiers.pairNodes, List.length_cons, List.length_append] at h₁
  omega

/-- A finite list has a bound. -/
theorem exists_bound {α : Type v} (f : α → Nat) : ∀ M : List α, ∃ K, ∀ G ∈ M, f G ≤ K
  | [] => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | G :: M => by
    obtain ⟨K, hK⟩ := exists_bound f M
    refine ⟨max (f G) K, fun G' hG' => ?_⟩
    rcases List.mem_cons.mp hG' with rfl | h
    · exact Nat.le_max_left _ _
    · exact (hK G' h).trans (Nat.le_max_right _ _)

/-- A renamed term under constant values keeps its height. -/
theorem height_rename_subst_symbol (c : Symbol) (f : Nat → Nat) (t : Term Symbol) :
    height ((t.rename f).subst fun _ => .symbol c) = height t := by
  rw [Term.subst_rename]
  exact Unifiers.height_subst_symbol c t

/-! ## Gluing heights over components -/

/-- **`H_d` needs only the connected matchings** (Definition 7.2, RES-072, with the first step of
Proposition 7.4 "Low cycle rank", RES-074, of Paper IV at main 1bc4e5e9): when every connected
matching has a ground unifier under which the arguments on `R` of its instances have height at
most `d`, every matching has one. The ground unifiers of the components glue. -/
theorem satisfiesHeight_of_connected {P : ι → Clause Symbol} {R : Symbol → Prop} {d : Nat}
    (c : Symbol)
    (h : ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ → Connected Γ →
      ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
        ∀ o a, Γ.literal P o = some a → R a.symbol →
          height ((a.arg.rename (slot o.inst)).subst σ) ≤ d) :
    SatisfiesHeight P R d := by
  classical
  intro Γ hΓ
  have hb := fun l (hl : l ∈ Γ.links) => hΓ.inst_lt hl
  let Good : (Nat → Prop) → (Nat → Term Symbol) → Prop := fun S τ =>
    SolvesOn P Γ S τ ∧ (∀ x y, Term.Absent y (τ x)) ∧
      ∀ o a, S o.inst → Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst τ) ≤ d
  have hgood : ∀ n < Γ.instances.length, ∃ τ, Good (Γ.Reaches n) τ := by
    intro n hn
    have hS : ∀ l ∈ Γ.links, Γ.Reaches n l.1.inst → Γ.Reaches n l.2.inst :=
      fun l hl => (reaches_link_iff n hl).1
    obtain ⟨σ, hσ, hg, hh⟩ := h _ (isMatching_restrict hΓ hS) (connected_restrict hn)
    refine ⟨fun z => σ (renameSlots (renumber Γ (Γ.Reaches n)) z),
      solvesOn_of_restrict hb hS hσ, fun x y => hg _ y, fun o a ho ha hR => ?_⟩
    have hk : o.inst ∈ kept Γ (Γ.Reaches n) :=
      mem_kept.mpr ⟨Interaction.inst_lt_of_literal_eq_some ha, ho⟩
    have h₁ := hh (o.relabel (renumber Γ (Γ.Reaches n))) a
      (by rw [literal_restrict hk]; exact ha) hR
    simp only [Term.subst_rename, renameSlots_slot, Occurrence.relabel_inst] at h₁ ⊢
    exact h₁
  let pick : (Nat → Prop) → Nat → Term Symbol := fun S =>
    if hS : ∃ τ, Good S τ then Classical.choose hS else fun _ => .symbol c
  have hpick : ∀ S z y, Term.Absent y (pick S z) := by
    intro S z y
    simp only [pick]
    split
    · exact (Classical.choose_spec ‹∃ τ, Good S τ›).2.1 z y
    · trivial
  have hpickGood : ∀ n < Γ.instances.length, Good (Γ.Reaches n) (pick (Γ.Reaches n)) := by
    intro n hn
    simp only [pick, dite_eq_left (hgood n hn)]
    exact Classical.choose_spec (hgood n hn)
  let G : Nat → Term Symbol := fun z =>
    match unslot z with
    | some (n, _) => pick (Γ.Reaches n) z
    | none => .symbol c
  have hG : ∀ n y, G (slot n y) = pick (Γ.Reaches n) (slot n y) := by
    intro n y
    simp [G]
  refine ⟨G, Interaction.solves_equations_iff.2 fun l hl s t hs ht => ?_, fun z y => ?_,
    fun o a ha hR => ?_⟩
  · have hn := Interaction.inst_lt_of_argument_eq_some hs
    have hspec := (hpickGood _ hn).1 l hl (.refl _) s t hs ht
    obtain ⟨a, -, rfl⟩ := Interaction.argument_eq_some.mp hs
    obtain ⟨b, -, rfl⟩ := Interaction.argument_eq_some.mp ht
    have hadj : Γ.Adjacent l.1.inst l.2.inst := ⟨l, hl, Or.inl ⟨rfl, rfl⟩⟩
    rw [Term.subst_rename, Term.subst_rename] at hspec ⊢
    simp only [hG]
    rw [← reaches_eq_of_adjacent hadj]
    exact hspec
  · simp only [G]
    split
    · exact hpick _ _ _
    · trivial
  · have hn := Interaction.inst_lt_of_literal_eq_some ha
    have h₁ := (hpickGood _ hn).2.2 o a (.refl _) ha hR
    rw [Term.subst_rename] at h₁ ⊢
    simp only [hG]
    exact h₁

/-! ## One-symbol programmes -/

section OneSymbol

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **A ground unifier from the values on an order.** Let `θ` solve the equations of a matching
`Γ` of a one-symbol programme, and let the arguments of the instances, read off an order of `Γ`
moved to the core's two-literal programme, take values of height at most `K` under `θ`. Then `θ`,
made ground by sending every variable to the symbol `b`, is a ground unifier of `Γ` under which
every argument on `R` has height at most `K`. -/
theorem OneSymbol.ground_of_values (hP : OneSymbol P R b E negAt posAt)
    {Γ : TranscendentalSyntax.Interaction ι} {d : Nat} {x : Nat → Nat}
    (hx : Order (Γ.movePositions (toTwo negAt)) d x) {θ : Nat → Term Symbol}
    (hθ : Solves (Γ.equations P) θ) {K : Nat}
    (hK : ∀ k ≤ d,
      height ((leftArg (flowsOn b E) (Γ.movePositions (toTwo negAt)) (x k)).subst θ) ≤ K ∧
      height ((rightArg (flowsOn b E) (Γ.movePositions (toTwo negAt)) (x k)).subst θ) ≤ K) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ z y, Term.Absent y (σ z)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ K := by
  refine ⟨fun z => (θ z).subst fun _ => .symbol b, fun e he => ?_,
    fun z y => Unifiers.absent_subst_symbol b y _, fun o a ha hR => ?_⟩
  · rw [← Term.subst_comp, ← Term.subst_comp, hθ e he]
  · obtain ⟨i, hi, hai⟩ := exists_of_literal_eq_some ha
    have hn : o.inst < Γ.instances.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨k, hk, hxk⟩ := hx.2.1 o.inst hn
    have hpos : PositionOn P R i o.pos := ⟨a, hai, hR⟩
    have hi' : (Γ.movePositions (toTwo negAt)).instances[x k]? = some i := by
      rw [hxk]
      exact hi
    rw [← Term.subst_comp, Unifiers.height_subst_symbol]
    rcases hP.only i o.pos hpos with he | he
    · rw [he, hP.neg i ⟨_, hpos⟩] at hai
      cases hai
      have h₁ := (hK k hk).1
      rw [leftArg_eq hi', hxk] at h₁
      exact h₁
    · rw [he, hP.pos i ⟨_, hpos⟩] at hai
      cases hai
      have h₁ := (hK k hk).2
      rw [rightArg_eq hi', hxk] at h₁
      exact h₁

/-- **The values under `H_d`**: a matching of the core's two-literal programme whose instances
have positions on `R`, moved to the positions of `P`, is a matching of `P`; under `H_d`, it has
a solution under which the arguments of its instances have height at most `d`. -/
theorem OneSymbol.values_le_of_height (hP : OneSymbol P R b E negAt posAt) {d : Nat}
    (hd : SatisfiesHeight P R d) {δ : TranscendentalSyntax.Interaction ι}
    (hpos : ∀ (n : Nat) i, δ.instances[n]? = some i → HasPosition P R i)
    (hm : IsMatching (programme (flowsOn b E)) R δ) :
    ∃ σ : Nat → Term Symbol, Solves (δ.equations (programme (flowsOn b E))) σ ∧
      ∀ n i, δ.instances[n]? = some i →
        height ((leftArg (flowsOn b E) δ n).subst σ) ≤ d ∧
        height ((rightArg (flowsOn b E) δ n).subst σ) ≤ d := by
  obtain ⟨σ, hσ, -, hh⟩ := hd _ (hP.isMatching_fromTwo hpos hm)
  rw [hP.equations_fromTwo hpos hm] at hσ
  refine ⟨σ, hσ, fun n i hi => ?_⟩
  have hl := Interaction.literal_eq_some.mpr (neg_item (F := flowsOn b E) hi)
  have hr := Interaction.literal_eq_some.mpr (pos_item (F := flowsOn b E) hi)
  have h₁ := hh _ _ (hP.literal_fromTwo hpos hl) hP.mem
  have h₂ := hh _ _ (hP.literal_fromTwo hpos hr) hP.mem
  simp only [Interaction.moveOccurrence_inst] at h₁ h₂
  rw [leftArg_eq hi, rightArg_eq hi]
  exact ⟨h₁, h₂⟩

/-- **Proposition "Route flows"(1), from `H_d`: the heights of the flows of the routes** (RES-130,
being placed in Paper IV Section 7.9). Under `H_d`, the two arguments of the flow of every route
of a one-symbol programme have height at most `d`. -/
theorem OneSymbol.route_flows_height_le (hP : OneSymbol P R b E negAt posAt) {d : Nat}
    (hd : SatisfiesHeight P R d) {j : ι} {js : List ι} (hj : HasPosition P R j)
    (hjs : ∀ j' ∈ js, HasPosition P R j') (hr : IsRoute E j js) {a a' : Term Symbol}
    (hf : FlowOf (pathOfWord E j js) a a') : height a ≤ d ∧ height a' ≤ d := by
  have ha := admissible_wordMatching (A := R) (closed := false) hP.mem hr
    (fun h => absurd h Bool.false_ne_true)
  have hm := (admissible_iff.1 ha).1
  have hpos := hasPosition_wordMatching (closed := false) hj hjs
  obtain ⟨σ, hσ, hb⟩ := hP.values_le_of_height hd hpos hm
  have hx := order_wordMatching j js false
  have hnc : ¬ Edge (wordMatching j js false) (id js.length) (id 0) := fun he => by
    simpa using edge_wordMatching_iff.mp he
  have hs := (read_solves_iff hx ha hnc σ).mp hσ
  have hren := renamed_readPath (F := flowsOn b E) js.length 0 j js rfl rfl
    (word_of_wordMatching j js false)
  have hreal := (realizes_of_renamed hren _ _).mpr (Path.realizes_of_solves _ σ hs)
  obtain ⟨h₁, h₂⟩ := height_le_of_flowOf hf hreal
  have hlast := getLast_eq_of_word (δ := wordMatching j js false) (x := id) rfl rfl
    (word_of_wordMatching j js false)
  simp only [read_first, read_last, id, Nat.zero_add] at h₁ h₂ hlast
  exact ⟨h₁.trans (hb 0 j rfl).1, h₂.trans (hb js.length _ hlast).2⟩

theorem allRules_pathOf {Q : Term Symbol → Term Symbol → Prop} :
    ∀ (K : Term Symbol × Term Symbol) (Ks : List (Term Symbol × Term Symbol)), Q K.1 K.2 →
      (∀ K' ∈ Ks, Q K'.1 K'.2) → (pathOf K Ks).allRules Q
  | _, [], h, _ => h
  | _, K' :: Ks, h, hs => ⟨h, allRules_pathOf K' Ks (hs K' List.mem_cons_self)
      fun K'' h'' => hs K'' (List.mem_cons_of_mem _ h'')⟩

/-- **Proposition "Route flows"(1), from `H_d`: finitely many flows** (RES-130, being placed in
Paper IV Section 7.9). Under `H_d`, the flows of the routes of a one-symbol programme with
finitely many indices, closed or not, are finitely many, up to renaming: they are over the
symbols of the programme and their arguments have height at most `d`. -/
theorem OneSymbol.route_flows_cover_of_height [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    {d : Nat} (hd : SatisfiesHeight P R d) :
    ∃ M : List (Term Symbol), ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      IsRoute E j js → ∀ a a', FlowOf (pathOfWord E j js) a a' →
        ∃ G ∈ M, Variant (.pair a a') G := by
  let S : List Symbol :=
    b :: (Finset.univ : Finset ι).toList.flatMap fun i => symbols (.pair (E i).1 (E i).2)
  refine ⟨enumerate S (2 ^ (d + 2)) (2 ^ (d + 2)), fun j js hj hjs hr a a' hf => ?_⟩
  have hS : ∀ i, Over S (.pair (E i).1 (E i).2) := fun i s hs =>
    List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), hs⟩)
  have hrules : (pathOfWord E j js).allRules fun a b => Over S (.pair a b) :=
    allRules_pathOf (E j) (js.map E) (hS j) fun K' hK' => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hK'
      exact hS i
  obtain ⟨h₁, h₂⟩ := hP.route_flows_height_le hd hj hjs hr hf
  exact finite_variants S _ _ (over_of_flowOf List.mem_cons_self hrules hf)
    (nodes_pair_le (Nat.max_le.mpr ⟨h₁, h₂⟩))

/-- Moving the positions of a matching moves the ends of its links. -/
theorem mem_endpoints_movePositions {Γ : TranscendentalSyntax.Interaction ι}
    {π : ι → Nat → Nat} {o : Occurrence} (ho : o ∈ Γ.endpoints) :
    Γ.moveOccurrence π o ∈ (Γ.movePositions π).endpoints := by
  simp only [Interaction.endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Interaction.movePositions_links, List.mem_map] at ho ⊢
  obtain ⟨l, hl, rfl | rfl⟩ := ho
  · exact ⟨_, ⟨l, hl, rfl⟩, Or.inl rfl⟩
  · exact ⟨_, ⟨l, hl, rfl⟩, Or.inr rfl⟩

/-- **Proposition "Route flows"(1), cycles** (RES-130, being placed in Paper IV Section 7.9), with
the bound `m - 1` in place of the placed `2m - 1`. Let a one-symbol programme satisfy (H) on `R`,
and let the flows of its closed routes have arguments of at most `m` nodes. Then every connected
matching that links every position on `R` of its instances (a matching whose graph is a cycle)
has a ground unifier under which every argument on `R` of every instance has height at most
`m - 1`. -/
theorem OneSymbol.cycle_height_le (hP : OneSymbol P R b E negAt posAt) (hH : SatisfiesH P R)
    {m : Nat}
    (hm : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsClosedRoute E j js →
      ∀ u u', FlowOf (pathOfWord E j js) u u' → nodes u ≤ m ∧ nodes u' ≤ m)
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) (hc : Connected Γ)
    (hall : ∀ o a, Γ.literal P o = some a → R a.symbol → o ∈ Γ.endpoints) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ z y, Term.Absent y (σ z)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ m - 1 := by
  cases hlinks : Γ.links with
  | nil =>
    refine ⟨fun _ => .symbol b, fun e he => ?_, fun _ _ => trivial, fun o a ha hR => ?_⟩
    · simp [Interaction.equations, hlinks] at he
    · have h₁ := hall o a ha hR
      simp [Interaction.endpoints, hlinks] at h₁
  | cons l₀ ls =>
    have hpos := hasPosition_of_connected hΓ hc (l₀ := l₀)
      (by rw [hlinks]; exact List.mem_cons_self)
    have hpos' : ∀ (n : Nat) i, (Γ.movePositions (toTwo negAt)).instances[n]? = some i →
        HasPosition P R i := fun n i h => hpos n i h
    have ha : (Γ.movePositions (toTwo negAt)).Admissible (programme (flowsOn b E)) R :=
      admissible_iff.2 ⟨hP.isMatching_toTwo hP.mem hΓ, connected_movePositions hc⟩
    obtain ⟨d, x, hx⟩ := order_exists ha
    have hxd : x d < Γ.instances.length := hx.1.1 d (Nat.le_refl d)
    obtain ⟨i, hi⟩ : ∃ i, Γ.instances[x d]? = some i := ⟨_, List.getElem?_eq_getElem hxd⟩
    have hpi := hpos _ _ hi
    have hlit : Γ.literal P ⟨x d, posAt i⟩ = some ⟨.pos, b, (E i).2⟩ := by
      rw [literal_eq_literalAt (o := ⟨x d, posAt i⟩) hi]
      exact hP.pos i hpi
    have hend := mem_endpoints_movePositions (π := toTwo negAt) (hall _ _ hlit hP.mem)
    rw [Interaction.moveOccurrence_of_some (o := ⟨x d, posAt i⟩) hi] at hend
    have hpd : ResourceInteraction.pos (x d) ∈ (Γ.movePositions (toTwo negAt)).endpoints := by
      have h₁ : toTwo negAt i (posAt i) = 1 := by
        rw [toTwo, ite_eq_right (hP.negAt_ne_posAt hpi).symm]
      rw [h₁] at hend
      exact hend
    have hcl := closing_of_linked hx ha hpd
    obtain ⟨σ₀, hσ₀⟩ := hH Γ hΓ
    obtain ⟨θ, hθ⟩ : ∃ θ, Principal ((Γ.movePositions (toTwo negAt)).equations
        (programme (flowsOn b E))) θ :=
      ResourceClosure.principal_exists ⟨σ₀, by rw [hP.equations_toTwo hΓ]; exact hσ₀⟩
    have hv := cycle_values_le hx ha hcl hθ (K := m - 1) fun x' hx' hc' u u' hf => by
      obtain ⟨j, js, hj, hjs, hr, hf'⟩ := closedRoute_of_read hpos' ha hx' hc' hf
      obtain ⟨h₁, h₂⟩ := hm j js hj hjs hr u u' hf'
      have e₁ := Unifiers.nodes_eq_pairs u
      have e₂ := Unifiers.nodes_eq_pairs u'
      omega
    exact hP.ground_of_values hx (by rw [← hP.equations_toTwo hΓ]; exact hθ.1) hv

/-- **The connected matchings** (the converse of Proposition "Route flows"(1), RES-130, being
placed in Paper IV Section 7.9). Let a one-symbol programme with finitely many indices satisfy
(H) on `R`; let the flows of its closed routes have at most `K` pairs in their two arguments
together, and those of its routes at most `A` pairs in each argument. Then every connected
matching has a ground unifier under which every argument on `R` of every instance has height at
most `max hgt(P) (max K (2A))`. -/
theorem OneSymbol.connected_height_le [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hH : SatisfiesH P R) {K A : Nat}
    (hK : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsClosedRoute E j js →
      ∀ u u', FlowOf (pathOfWord E j js) u u' →
        (Unifiers.pairNodes u).length + (Unifiers.pairNodes u').length ≤ K)
    (hA : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
      ∀ u u', FlowOf (pathOfWord E j js) u u' →
        (Unifiers.pairNodes u).length ≤ A ∧ (Unifiers.pairNodes u').length ≤ A)
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) (hc : Connected Γ) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ z y, Term.Absent y (σ z)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ max (hgt P R) (max K (2 * A)) := by
  cases hlinks : Γ.links with
  | nil =>
    refine ⟨fun _ => .symbol b, fun e he => ?_, fun _ _ => trivial, fun o a ha hR => ?_⟩
    · simp [Interaction.equations, hlinks] at he
    · obtain ⟨i, -, hit⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp ha)
      rw [height_rename_subst_symbol]
      exact (height_le_hgt i a (List.mem_of_getElem? hit) hR).trans (Nat.le_max_left _ _)
  | cons l₀ ls =>
    have hpos := hasPosition_of_connected hΓ hc (l₀ := l₀)
      (by rw [hlinks]; exact List.mem_cons_self)
    have hpos' : ∀ (n : Nat) i, (Γ.movePositions (toTwo negAt)).instances[n]? = some i →
        HasPosition P R i := fun n i h => hpos n i h
    have ha : (Γ.movePositions (toTwo negAt)).Admissible (programme (flowsOn b E)) R :=
      admissible_iff.2 ⟨hP.isMatching_toTwo hP.mem hΓ, connected_movePositions hc⟩
    obtain ⟨d, x, hx⟩ := order_exists ha
    obtain ⟨σ₀, hσ₀⟩ := hH Γ hΓ
    obtain ⟨θ, hθ⟩ : ∃ θ, Principal ((Γ.movePositions (toTwo negAt)).equations
        (programme (flowsOn b E))) θ :=
      ResourceClosure.principal_exists ⟨σ₀, by rw [hP.equations_toTwo hΓ]; exact hσ₀⟩
    have hθ' : Solves (Γ.equations P) θ := by rw [← hP.equations_toTwo hΓ]; exact hθ.1
    have hle : ∀ {n : Nat}, n ≤ max K (2 * A) → n ≤ max (hgt P R) (max K (2 * A)) :=
      fun h => h.trans (Nat.le_max_right _ _)
    by_cases hcl : Edge (Γ.movePositions (toTwo negAt)) (x d) (x 0)
    · have hv := cycle_values_le hx ha hcl hθ (K := K) fun x' hx' hc' u u' hf => by
        obtain ⟨j, js, hj, hjs, hr, hf'⟩ := closedRoute_of_read hpos' ha hx' hc' hf
        exact hK j js hj hjs hr u u' hf'
      exact hP.ground_of_values hx hθ' fun k hk =>
        ⟨hle ((hv k hk).1.trans (Nat.le_max_left _ _)),
          hle ((hv k hk).2.trans (Nat.le_max_left _ _))⟩
    · have hv := path_values_le hx ha hcl hθ (K := 2 * A)
        (fun u u' hf => by
          obtain ⟨j, js, hj, hjs, hr, hf'⟩ := route_of_read hpos' ha hx (s := 0) (e := d)
            (by omega) hf
          have h₁ := hA j js hj hjs hr u u' hf'
          have h₂ := Unifiers.height_le_pairs u
          have h₃ := Unifiers.height_le_pairs u'
          omega)
        (fun k hk a a' c c' hab hcc => by
          obtain ⟨j, js, hj, hjs, hr, hf'⟩ := route_of_read hpos' ha hx (s := 0) (e := k)
            (by omega) hab
          obtain ⟨j₂, js₂, hj₂, hjs₂, hr₂, hf₂⟩ := route_of_read hpos' ha hx (s := k + 1)
            (e := d - k - 1) (by omega) hcc
          have h₁ := hA j js hj hjs hr a a' hf'
          have h₂ := hA j₂ js₂ hj₂ hjs₂ hr₂ c c' hf₂
          omega)
      exact hP.ground_of_values hx hθ' fun k hk =>
        ⟨hle ((hv k hk).1.trans (Nat.le_max_right _ _)),
          hle ((hv k hk).2.trans (Nat.le_max_right _ _))⟩

/-- **Proposition "Route flows"(1)** (RES-130, being placed in Paper IV (Resources) Section 7.9,
"Two positions per index"), for one-symbol programmes with finitely many indices: let `P`
satisfy (H) on `R`. Then `P` has uniform height `UH` on `R` exactly when the flows of its closed
routes are finitely many, up to renaming. -/
theorem OneSymbol.uniformHeight_iff [Fintype ι] (hP : OneSymbol P R b E negAt posAt)
    (hH : SatisfiesH P R) :
    UniformHeight P R ↔ ∃ M : List (Term Symbol), ∀ j js, HasPosition P R j →
      (∀ j' ∈ js, HasPosition P R j') → IsClosedRoute E j js → ∀ a a',
        FlowOf (pathOfWord E j js) a a' → ∃ G ∈ M, Variant (.pair a a') G := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨M, hM⟩ := hP.route_flows_cover_of_height hd
    exact ⟨M, fun j js hj hjs hr => hM j js hj hjs hr.1⟩
  · rintro ⟨M, hM⟩
    obtain ⟨M', hM'⟩ := route_flows_cover E (HasPosition P R) (Finset.univ : Finset ι).toList
      (fun j _ => Finset.mem_toList.mpr (Finset.mem_univ j)) hM
    obtain ⟨K, hK⟩ := exists_bound (fun G => (Unifiers.pairNodes G).length) M
    obtain ⟨K', hK'⟩ := exists_bound (fun G => (Unifiers.pairNodes G).length) M'
    refine ⟨max (hgt P R) (max K (2 * K')), satisfiesHeight_of_connected b
      fun Γ hΓ hc => hP.connected_height_le hH (fun j js hj hjs hr u u' hf => ?_)
        (fun j js hj hjs hr u u' hf => ?_) hΓ hc⟩
    · obtain ⟨G, hG, hv⟩ := hM j js hj hjs hr u u' hf
      exact pairs_le_of_variant hv (hK G hG)
    · obtain ⟨G, hG, hv⟩ := hM' j js hj hjs hr u u' hf
      have h₁ := pairs_le_of_variant hv (hK' G hG)
      omega

/-- A term of height `H` has fewer than `2^H` pairs. -/
theorem length_pairNodes_lt_pow (t : Term Symbol) :
    (Unifiers.pairNodes t).length + 1 ≤ 2 ^ height t := by
  have h₁ := Residuals.nodes_add_one_le_pow t
  rw [Unifiers.nodes_eq_pairs, Nat.pow_succ] at h₁
  omega

/-- **`H_d` from the heights of the flows of the routes** (for the last step of the proof of
Theorem "Shift-graded clauses"(1), RES-139, being placed in Paper IV Section 7.9: "`d` from the
sizes of the unifications that make up a matching"). Let a one-symbol programme with finitely
many indices satisfy (H) on `R`, and let the flows of its routes have arguments of height at most
`H`. Then it satisfies `H_d` for `d = max hgt(P) (2^(H+1) - 2)`. With `H = h + cν`, this is at
most `2^(h+cν+1)`, half the placed `2^(h+cν+2)`. -/
theorem OneSymbol.satisfiesHeight_of_route_heights [Fintype ι]
    (hP : OneSymbol P R b E negAt posAt) (hH : SatisfiesH P R) {H : Nat}
    (hroutes : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
      ∀ u u', FlowOf (pathOfWord E j js) u u' → height u ≤ H ∧ height u' ≤ H) :
    SatisfiesHeight P R (max (hgt P R) (2 ^ (H + 1) - 2)) := by
  have hA : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
      ∀ u u', FlowOf (pathOfWord E j js) u u' →
        (Unifiers.pairNodes u).length ≤ 2 ^ H - 1 ∧ (Unifiers.pairNodes u').length ≤ 2 ^ H - 1 := by
    intro j js hj hjs hr u u' hf
    obtain ⟨h₁, h₂⟩ := hroutes j js hj hjs hr u u' hf
    have e₁ := length_pairNodes_lt_pow u
    have e₂ := length_pairNodes_lt_pow u'
    have p₁ : 2 ^ height u ≤ 2 ^ H := Nat.pow_le_pow_right (by omega) h₁
    have p₂ : 2 ^ height u' ≤ 2 ^ H := Nat.pow_le_pow_right (by omega) h₂
    omega
  have hd : max (hgt P R) (max (2 * (2 ^ H - 1)) (2 * (2 ^ H - 1))) =
      max (hgt P R) (2 ^ (H + 1) - 2) := by
    have hp : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    rw [Nat.max_self, Nat.pow_succ]
    congr 1
    omega
  rw [← hd]
  exact satisfiesHeight_of_connected b fun Γ hΓ hc =>
    hP.connected_height_le hH (fun j js hj hjs hr u u' hf => by
      obtain ⟨h₁, h₂⟩ := hA j js hj hjs hr.1 u u' hf
      omega) hA hΓ hc

end OneSymbol

end Matchings
end Contraction
