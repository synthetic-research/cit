import TranscendentalSyntax.Terms.Unification.TotalExecutableUnifier
import TranscendentalSyntax.Width.Patterns.Alphabet
import TranscendentalSyntax.Width.Patterns.FinitePatterns
import TranscendentalSyntaxMathlib.Width.GroundRoutes

/-!
# Deciding `H_d` for one-symbol programmes

Proposition 7.5(2) (RES-075) of Paper IV (Resources) at main 1bc4e5e9, "`H_d` is decidable", for
the one-symbol programmes of `Width/RouteFlows.lean` with finitely many indices, listed in `idx`
(Section 7.9, "Two positions per index", being placed): a check that computes, with a proof that it
is correct, and the decision derived from it. The printed proof computes summaries of rooted tree
matchings from the leaves up. Here the connected matchings are those of the routes
(`Width/GroundRoutes.lean`), and the check computes the relations that the routes give between
ground values within height `d`, a finite monoid of relations.

* **Ground values over finitely many symbols** (`groundValues`, `mem_groundValues`,
  `valuePairs_project`): the ground terms within height `d` over `b` and the symbols of the flows
  form a finite set `G`. Values along a word whose flows are over these symbols stay values along
  it when every other symbol is replaced by `b` (the printed proof's `nil`), so only values in `G`
  matter.
* **Decisions by the certified unifier** (`solvableB`, `partnersB`, `stepB`): whether a finite
  system of equations has a solution is decided by the core's total unifier, which returns a
  derivation of a principal unifier or a refutation (`solvableB_iff`); so are the partners
  (`partnersB_iff`) and the steps between ground values (`stepB_iff`).
* **Pairs along routes** (`stepPairs`, `composePairs`, `routePairs`, `mem_routePairs`): the
  relation on `G` that a route gives, a finite set of pairs, composed letter by letter.
* **Route triples** (`saturate`, `routeTriples`, `mem_routeTriples`,
  `exists_route_of_mem_routeTriples`): the first letter, the last letter and the relation of every
  route, computed by saturation from the routes of one letter, adding a partner in front. At most
  `|J|² 2^(|G|²)` triples can appear (`card_le_of_tripleIn`), so the saturation stops, closed.
* **The check** (`heightCheck`, `OneSymbol.heightCheck_iff`, `OneSymbol.decideSatisfiesHeight`):
  `H_d` holds exactly when every route triple has a pair of values, and every triple whose last
  letter is followed by its first has a pair `(g, g)`. The decision of `H_d` is `decidable_of_iff`
  of the check, with no classical instance.

The check takes the one-symbol data with `P`; `Width/OneSymbolData.lean` reads them off the
clauses, so that the decision takes the programme alone (`IsOneSymbol.decideSatisfiesHeight`). The
test on the closed routes could be dropped by `Width/ClosingValues.lean`; it is kept, at the cost
of one unification and one search through `G` per triple.

Uses, from the core: `TotalExecutableUnifier.solve`, `TotalUnification.Result`;
`FiniteUnification.Equation`, `Solves`, `Derivation.principal`;
`UnificationObstructions.Unsatisfiable`; `ResourceAlphabet.enumerate`, `leaves`,
`enumerate_complete`, `Over`, `project`, `project_subst`; `ResourceOverlay.occurrences`;
`GroundBasis.symbols`, `Instance`; `ProtectedFork.height`; `Term.Absent`,
`Term.subst_congr_of_absent`, `Term.subst_id`, `Term.subst_rename`; `slot`, `unslot_slot`;
`ResourceInteraction.Literal`. From Mathlib:
`Finset.filter`, `Finset.product`, `Finset.powerset`, `Finset.biUnion`, `Finset.image`,
`Finset.card_le_card`, `Finset.card_lt_card`, `Finset.card_product`, `Finset.card_powerset`. From
this package: `Width/GroundRoutes.lean` (`GroundWithin`, `ValueStep`, `valuePairs`,
`valuePairs_mono`, `OneSymbol.satisfiesHeight_iff_valuePairs`), `Width/RouteFlows.lean`
(`OneSymbol`, `literalAt`, `HasPosition`), `Width/ProgrammeWords.lean` (`Partners`, `IsRoute`,
`IsClosedRoute`) and `Width/Matchings.lean` (`SatisfiesHeight`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourceInteraction FiniteUnification GroundBasis ProtectedFork
  ResourceAlphabet GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Saturation -/

section Saturation

variable {α : Type*} [DecidableEq α]

/-- One more round of saturation lowers the number of elements still to be added. -/
theorem sub_card_union_lt {N : Nat} {s t : Finset α} (h : ¬ (t ⊆ s ∨ N ≤ s.card)) :
    N - (s ∪ t).card < N - s.card := by
  obtain ⟨h₁, h₂⟩ := not_or.mp h
  have h₃ : s.card < (s ∪ t).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left, fun he => h₁ (by rw [he]; exact Finset.subset_union_right)⟩)
  omega

/-- **Saturation**: add to `s` the elements of `f s` that pass `keep`, until nothing new appears
or there are `N` elements. When at most `N` elements pass `keep`, the result is closed under
`f` (`mem_saturate_of_mem`). -/
def saturate (keep : α → Bool) (N : Nat) (f : Finset α → Finset α) (s : Finset α) : Finset α :=
  if _h : (f s).filter (keep ·) ⊆ s ∨ N ≤ s.card then s
  else saturate keep N f (s ∪ (f s).filter (keep ·))
termination_by N - s.card
decreasing_by exact sub_card_union_lt (by assumption)

/-- The saturation contains the set it starts from. -/
theorem subset_saturate (keep : α → Bool) (N : Nat) (f : Finset α → Finset α) (s : Finset α) :
    s ⊆ saturate keep N f s := by
  rw [saturate]
  split_ifs with h
  · exact Finset.Subset.refl s
  · exact Finset.subset_union_left.trans (subset_saturate keep N f _)
termination_by N - s.card
decreasing_by exact sub_card_union_lt h

/-- A property of the starting set that `f` keeps, on the elements that pass `keep`, holds on
the saturation. -/
theorem forall_mem_saturate (keep : α → Bool) (N : Nat) (f : Finset α → Finset α)
    (p : α → Prop) (hf : ∀ s : Finset α, (∀ x ∈ s, p x) → ∀ x ∈ f s, keep x = true → p x)
    (s : Finset α) (hs : ∀ x ∈ s, p x) : ∀ x ∈ saturate keep N f s, p x := by
  rw [saturate]
  split_ifs with h
  · exact hs
  · refine forall_mem_saturate keep N f p hf _ fun x hx => ?_
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hs x hx
    · exact hf s hs x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
termination_by N - s.card
decreasing_by exact sub_card_union_lt h

/-- **The saturation is closed** when at most `N` elements pass `keep` and those of `s` do: an
element that `f` gives on it and that passes `keep` is in it. -/
theorem mem_saturate_of_mem (keep : α → Bool) (N : Nat) (f : Finset α → Finset α)
    (hN : ∀ s : Finset α, (∀ x ∈ s, keep x = true) → s.card ≤ N) (s : Finset α)
    (hs : ∀ x ∈ s, keep x = true) {x : α} (hx : x ∈ f (saturate keep N f s))
    (hk : keep x = true) : x ∈ saturate keep N f s := by
  rw [saturate] at hx ⊢
  split_ifs at hx ⊢ with h
  · rcases h with h | h
    · exact h (Finset.mem_filter.mpr ⟨hx, hk⟩)
    · by_contra hxs
      have h₁ := hN (insert x s) fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hk
        · exact hs y hy
      rw [Finset.card_insert_of_notMem hxs] at h₁
      omega
  · refine mem_saturate_of_mem keep N f hN _ (fun y hy => ?_) hx hk
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hs y hy
    · exact (Finset.mem_filter.mp hy).2
termination_by N - s.card
decreasing_by exact sub_card_union_lt h

end Saturation

/-! ## Decisions by the certified unifier -/

/-- A substitution leaves a ground term unchanged. -/
theorem subst_of_ground {g : Term Symbol} (hg : ∀ y, Term.Absent y g) (τ : Nat → Term Symbol) :
    g.subst τ = g :=
  (Term.subst_congr_of_absent fun v hv => absurd (hg v) hv).trans (Term.subst_id g)

section Decisions

variable [DecidableEq Symbol]

/-- Whether a finite system of equations has a solution, decided by the core's certified total
unifier. -/
def solvableB (eqs : List (Equation Symbol)) : Bool :=
  match TotalExecutableUnifier.solve eqs with
  | .solved _ _ => true
  | .impossible _ => false

/-- **The unifier decides solvability**: the core's total unifier finds a solution exactly when
there is one, a derivation of a principal unifier or a refutation. -/
theorem solvableB_iff (eqs : List (Equation Symbol)) :
    solvableB eqs = true ↔ ∃ ρ : Nat → Term Symbol, Solves eqs ρ := by
  unfold solvableB
  split
  · rename_i μ c _
    exact ⟨fun _ => ⟨μ, c.principal.1⟩, fun _ => rfl⟩
  · rename_i r _
    exact ⟨fun h => absurd h Bool.false_ne_true, fun ⟨ρ, hρ⟩ => absurd hρ (r ρ)⟩

/-- Whether `E j'` follows `E j`, that is, whether they are partners: the right argument of
`E j` and the left argument of `E j'` unify once renamed apart. -/
def partnersB (E : ι → Term Symbol × Term Symbol) (j j' : ι) : Bool :=
  solvableB [((E j).2.rename (slot 0), (E j').1.rename (slot 1))]

/-- **Partners are decided by the unifier**: the two arguments unify once renamed apart, by
`slot 0` and `slot 1`, exactly when they have a common instance. -/
theorem partnersB_iff (E : ι → Term Symbol × Term Symbol) (j j' : ι) :
    partnersB E j j' = true ↔ Partners E j j' := by
  rw [partnersB, solvableB_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    have h := hρ _ List.mem_cons_self
    simp only [Term.subst_rename] at h
    exact ⟨_, ⟨_, rfl⟩, ⟨_, h.symm⟩⟩
  · rintro ⟨x, ⟨ρ, hρ⟩, ⟨τ, hτ⟩⟩
    let σ : Nat → Term Symbol := fun z =>
      match unslot z with
      | some (0, y) => ρ y
      | some (_ + 1, y) => τ y
      | none => .var z
    refine ⟨σ, fun e he => ?_⟩
    rw [List.mem_singleton] at he
    subst he
    simp only [Term.subst_rename]
    have h₁ : (fun y => σ (slot 0 y)) = ρ := funext fun y => by simp [σ, unslot_slot]
    have h₂ : (fun y => σ (slot 1 y)) = τ := funext fun y => by simp [σ, unslot_slot]
    rw [h₁, h₂, hρ, hτ]

/-- Whether the ground terms `g` and `g'` are the two arguments of an instance of `E j`. -/
def stepB (E : ι → Term Symbol × Term Symbol) (j : ι) (g g' : Term Symbol) : Bool :=
  solvableB [((E j).1, g), ((E j).2, g')]

/-- **Steps are decided by the unifier**: for ground `g` and `g'`, the equations
`E_j.1 = g` and `E_j.2 = g'` have a solution exactly when `g` and `g'` are the two arguments of
an instance of `E j`. -/
theorem stepB_iff (E : ι → Term Symbol × Term Symbol) (j : ι) {g g' : Term Symbol}
    (hg : ∀ y, Term.Absent y g) (hg' : ∀ y, Term.Absent y g') :
    stepB E j g g' = true ↔
      ∃ τ : Nat → Term Symbol, (E j).1.subst τ = g ∧ (E j).2.subst τ = g' := by
  rw [stepB, solvableB_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    have h₁ := hτ _ List.mem_cons_self
    have h₂ := hτ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [subst_of_ground hg] at h₁
    rw [subst_of_ground hg'] at h₂
    exact ⟨τ, h₁, h₂⟩
  · rintro ⟨τ, h₁, h₂⟩
    refine ⟨τ, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · change (E j).1.subst τ = g.subst τ
      rw [subst_of_ground hg, h₁]
    · change (E j).2.subst τ = g'.subst τ
      rw [subst_of_ground hg', h₂]

end Decisions

/-! ## Ground values over finitely many symbols -/

section Values

/-- A variable that occurs in a term is not absent from it. -/
theorem not_absent_of_mem_occurrences {x : Nat} :
    ∀ {t : Term Symbol}, x ∈ ResourceOverlay.occurrences t → ¬ Term.Absent x t
  | .var y, h, ha => by
    simp only [ResourceOverlay.occurrences, List.mem_singleton] at h
    exact ha h.symm
  | .symbol _, h, _ => by simp [ResourceOverlay.occurrences] at h
  | .pair _ _, h, ha => by
    rcases List.mem_append.mp h with h | h
    · exact not_absent_of_mem_occurrences h ha.1
    · exact not_absent_of_mem_occurrences h ha.2

/-- The leaves with no variables are the symbols of `S`: ground terms of height `0` over `S`. -/
theorem ground_of_mem_leaves {S : List Symbol} {t : Term Symbol}
    (h : t ∈ ResourceAlphabet.leaves S 0) : GroundWithin 0 t ∧ Over S t := by
  rcases List.mem_append.mp h with h | h
  · simp at h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    refine ⟨⟨fun _ => trivial, Nat.le_refl _⟩, fun s hs => ?_⟩
    rw [show symbols (Term.symbol a) = [a] from rfl, List.mem_singleton] at hs
    exact hs ▸ ha

/-- The core's enumeration of the terms within height `d` over `S`, with no variables, lists
ground terms within height `d` over `S`. -/
theorem ground_of_mem_enumerate {S : List Symbol} :
    ∀ {d : Nat} {t : Term Symbol}, t ∈ ResourceAlphabet.enumerate S 0 d →
      GroundWithin d t ∧ Over S t
  | 0, _, h => by
    rw [ResourceAlphabet.enumerate] at h
    exact ground_of_mem_leaves h
  | d + 1, _, h => by
    rw [ResourceAlphabet.enumerate] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨hg, hh⟩, hS⟩ := ground_of_mem_leaves h
      exact ⟨⟨hg, by omega⟩, hS⟩
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨hga, hha⟩, hSa⟩ := ground_of_mem_enumerate ha
      obtain ⟨⟨hgb, hhb⟩, hSb⟩ := ground_of_mem_enumerate hb
      refine ⟨⟨fun y => ⟨hga y, hgb y⟩, ?_⟩, fun s hs => ?_⟩
      · change 1 + max (height a) (height b) ≤ d + 1
        omega
      · rcases List.mem_append.mp hs with hs | hs
        · exact hSa s hs
        · exact hSb s hs

variable [DecidableEq Symbol]

/-- The ground terms within height `d` over the symbols `S`, a finite set: the core's enumeration
of the terms within height `d` over `S`, with no variables. -/
def groundValues (S : List Symbol) (d : Nat) : Finset (Term Symbol) :=
  (ResourceAlphabet.enumerate S 0 d).toFinset

/-- The ground values within height `d` over `S` are the ground terms within height `d` over
`S`. -/
theorem mem_groundValues {S : List Symbol} {d : Nat} {t : Term Symbol} :
    t ∈ groundValues S d ↔ GroundWithin d t ∧ Over S t := by
  rw [groundValues, List.mem_toFinset]
  refine ⟨ground_of_mem_enumerate, fun ⟨⟨hg, hh⟩, hS⟩ => ?_⟩
  exact ResourceAlphabet.enumerate_complete S 0 d t hS
    (fun _ hx => absurd (hg _) (not_absent_of_mem_occurrences hx)) hh

/-- Replacing symbols keeps the height. -/
theorem height_project (S : List Symbol) (c : Symbol) :
    ∀ t : Term Symbol, height (project S c t) = height t
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair a b => by
    change 1 + max (height (project S c a)) (height (project S c b)) =
      1 + max (height a) (height b)
    rw [height_project S c a, height_project S c b]

/-- Replacing symbols keeps the variables. -/
theorem absent_project (S : List Symbol) (c : Symbol) (y : Nat) :
    ∀ t : Term Symbol, Term.Absent y (project S c t) ↔ Term.Absent y t
  | .var _ => Iff.rfl
  | .symbol _ => Iff.rfl
  | .pair a b => and_congr (absent_project S c y a) (absent_project S c y b)

/-- With `c` in `S`, a term with its symbols outside `S` replaced by `c` is over `S`. -/
theorem over_project {S : List Symbol} {c : Symbol} (hc : c ∈ S) :
    ∀ t : Term Symbol, Over S (project S c t)
  | .var _ => fun _ h => by cases h
  | .symbol a => fun s hs => by
    change s ∈ [if a ∈ S then a else c] at hs
    rw [List.mem_singleton] at hs
    subst hs
    split_ifs with ha
    · exact ha
    · exact hc
  | .pair a b => fun s hs =>
    (List.mem_append.mp hs).elim (over_project hc a s) (over_project hc b s)

/-- **Values projected to `S`**: values along a word whose flows are over `S` stay values along it
when every symbol outside `S` is replaced by `c` (as in the proof of Proposition 7.5(2), RES-075,
with `c` in place of `nil`). -/
theorem valuePairs_project {S : List Symbol} {c : Symbol} {E : ι → Term Symbol × Term Symbol}
    {V V' : Term Symbol → Prop} (hV : ∀ t, V t → V' (project S c t)) :
    ∀ {w : List ι} {g g' : Term Symbol}, (∀ i ∈ w, Over S (E i).1 ∧ Over S (E i).2) →
      valuePairs E V w g g' → valuePairs E V' w (project S c g) (project S c g')
  | [], _, _, _, h => congrArg (project S c) h
  | j :: _, _, _, hS, ⟨g₁, ⟨h₁, h₂, τ, hτ₁, hτ₂⟩, hrest⟩ => by
    refine ⟨project S c g₁, ⟨hV _ h₁, hV _ h₂, fun x => project S c (τ x), ?_, ?_⟩,
      valuePairs_project hV (fun i hi => hS i (List.mem_cons_of_mem _ hi)) hrest⟩
    · rw [← hτ₁, project_subst S c _ τ (hS j List.mem_cons_self).1]
    · rw [← hτ₂, project_subst S c _ τ (hS j List.mem_cons_self).2]

/-- The ground values within height `d` are ground within height `d`. -/
theorem groundWithin_of_mem {S : List Symbol} {d : Nat} {t : Term Symbol}
    (h : t ∈ groundValues S d) : GroundWithin d t :=
  (mem_groundValues.mp h).1

/-- A ground term within height `d`, with its symbols outside `S` replaced by `c` in `S`, is a
ground value within height `d` over `S`. -/
theorem project_mem_groundValues {S : List Symbol} {c : Symbol} (hc : c ∈ S) {d : Nat}
    {t : Term Symbol} (h : GroundWithin d t) : project S c t ∈ groundValues S d :=
  mem_groundValues.mpr ⟨⟨fun y => (absent_project S c y t).mpr (h.1 y),
    (height_project S c t).trans_le h.2⟩, over_project hc t⟩

end Values




/-! ## Pairs of values along routes -/

section Pairs

variable [DecidableEq Symbol] (E : ι → Term Symbol × Term Symbol) (G : Finset (Term Symbol))

/-- The pairs of values in `G` that are the two arguments of an instance of `E j`. -/
def stepPairs (j : ι) : Finset (Term Symbol × Term Symbol) :=
  (G ×ˢ G).filter fun p => stepB E j p.1 p.2 = true

/-- The composite, on `G`, of two relations given by their pairs. -/
def composePairs (T T' : Finset (Term Symbol × Term Symbol)) :
    Finset (Term Symbol × Term Symbol) :=
  (G ×ˢ G).filter fun p => ∃ g ∈ G, (p.1, g) ∈ T ∧ (g, p.2) ∈ T'

/-- The pairs of values in `G` along the word `j :: js`. -/
def routePairs : ι → List ι → Finset (Term Symbol × Term Symbol)
  | j, [] => stepPairs E G j
  | j, j' :: js => composePairs G (stepPairs E G j) (routePairs j' js)

/-- The pairs along a route are pairs of values in `G`. -/
theorem routePairs_subset : ∀ (j : ι) (js : List ι), routePairs E G j js ⊆ G ×ˢ G
  | _, [] => Finset.filter_subset _ _
  | _, _ :: _ => Finset.filter_subset _ _

variable {E G}

/-- The step pairs of `E j` are the steps of `E j` between values in `G`, when the values in `G`
are ground. -/
theorem mem_stepPairs (hG : ∀ g ∈ G, ∀ y, Term.Absent y g) {j : ι} {g g' : Term Symbol} :
    (g, g') ∈ stepPairs E G j ↔ ValueStep E (· ∈ G) j g g' := by
  simp only [stepPairs, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hs⟩
    exact ⟨h₁, h₂, (stepB_iff E j (hG g h₁) (hG g' h₂)).mp hs⟩
  · rintro ⟨h₁, h₂, hs⟩
    exact ⟨⟨h₁, h₂⟩, (stepB_iff E j (hG g h₁) (hG g' h₂)).mpr hs⟩

/-- **The pairs along a route are the values along it**, in `G`. -/
theorem mem_routePairs (hG : ∀ g ∈ G, ∀ y, Term.Absent y g) :
    ∀ (j : ι) (js : List ι) (g g' : Term Symbol),
      (g, g') ∈ routePairs E G j js ↔ valuePairs E (· ∈ G) (j :: js) g g'
  | j, [], g, g' => by
    rw [routePairs, mem_stepPairs hG]
    constructor
    · intro h
      exact ⟨g', h, rfl⟩
    · rintro ⟨g₁, h, rfl⟩
      exact h
  | j, j' :: js, g, g' => by
    rw [routePairs, composePairs, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨-, g₁, -, h₁, h₂⟩
      exact ⟨g₁, (mem_stepPairs hG).mp h₁, (mem_routePairs hG j' js g₁ g').mp h₂⟩
    · rintro ⟨g₁, h₁, h₂⟩
      have h₂' := (mem_routePairs hG j' js g₁ g').mpr h₂
      exact ⟨⟨h₁.1, (Finset.mem_product.mp (routePairs_subset E G j' js h₂')).2⟩, g₁, h₁.2.1,
        (mem_stepPairs hG).mpr h₁, h₂'⟩

end Pairs

/-! ## The route triples -/

section Triples

variable [DecidableEq Symbol] [DecidableEq ι] (E : ι → Term Symbol × Term Symbol)
  (G : Finset (Term Symbol)) (J : Finset ι)

/-- The triples of the routes of one letter of `J`: the letter twice, and its step pairs. -/
def routeStart : Finset (ι × ι × Finset (Term Symbol × Term Symbol)) :=
  J.image fun j => (j, j, stepPairs E G j)

/-- One letter of `J` more in front of each triple: a partner of its first letter. -/
def routeNext (s : Finset (ι × ι × Finset (Term Symbol × Term Symbol))) :
    Finset (ι × ι × Finset (Term Symbol × Term Symbol)) :=
  s.biUnion fun t => (J.filter fun j => partnersB E j t.1 = true).image
    fun j => (j, t.2.1, composePairs G (stepPairs E G j) t.2.2)

/-- Whether a triple has its two letters in `J` and its pairs in `G`. -/
def tripleIn (t : ι × ι × Finset (Term Symbol × Term Symbol)) : Bool :=
  decide (t.1 ∈ J ∧ t.2.1 ∈ J ∧ t.2.2 ⊆ G ×ˢ G)

/-- **The route triples**: the first letter, the last letter, and the pairs of values in `G`
along every route of letters of `J`, by saturation; at most `|J|² 2^(|G|²)` triples pass
`tripleIn`. -/
def routeTriples : Finset (ι × ι × Finset (Term Symbol × Term Symbol)) :=
  saturate (tripleIn G J) (J.card * (J.card * 2 ^ (G.card * G.card))) (routeNext E G J)
    (routeStart E G J)

/-- **The check on the route triples**: every triple has a pair of values, and every triple
whose last letter is followed by its first has a pair `(g, g)`. -/
def triplesCheck (s : Finset (ι × ι × Finset (Term Symbol × Term Symbol))) : Bool :=
  decide (∀ t ∈ s, t.2.2.Nonempty ∧ (partnersB E t.2.1 t.1 = true → ∃ g ∈ G, (g, g) ∈ t.2.2))

variable {E G J}

/-- At most `|J|² 2^(|G|²)` triples pass `tripleIn`: they lie in `J × J × 2^(G × G)`, which is
not computed. -/
theorem card_le_of_tripleIn (s : Finset (ι × ι × Finset (Term Symbol × Term Symbol)))
    (hs : ∀ t ∈ s, tripleIn G J t = true) :
    s.card ≤ J.card * (J.card * 2 ^ (G.card * G.card)) := by
  have hU : s ⊆ J ×ˢ (J ×ˢ (G ×ˢ G).powerset) := fun t ht => by
    have h := of_decide_eq_true (hs t ht)
    exact Finset.mem_product.mpr
      ⟨h.1, Finset.mem_product.mpr ⟨h.2.1, Finset.mem_powerset.mpr h.2.2⟩⟩
  have hc := Finset.card_le_card hU
  rwa [Finset.card_product, Finset.card_product, Finset.card_powerset, Finset.card_product] at hc

/-- The triples of the routes of one letter pass `tripleIn`. -/
theorem tripleIn_start : ∀ t ∈ routeStart E G J, tripleIn G J t = true := by
  intro t ht
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
  exact decide_eq_true ⟨hj, hj, Finset.filter_subset _ _⟩

/-- The route triples pass `tripleIn`. -/
theorem tripleIn_routeTriples : ∀ t ∈ routeTriples E G J, tripleIn G J t = true :=
  forall_mem_saturate _ _ _ _ (fun _ _ _ _ hk => hk) _ tripleIn_start

/-- **Every route has its triple**. -/
theorem mem_routeTriples : ∀ (j : ι) (js : List ι), j ∈ J → (∀ j' ∈ js, j' ∈ J) →
    IsRoute E j js →
      (j, (j :: js).getLast (List.cons_ne_nil j js), routePairs E G j js) ∈ routeTriples E G J
  | j, [], hj, _, _ =>
    subset_saturate _ _ _ _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  | j, j' :: js, hj, hjs, hr => by
    have ht := mem_routeTriples j' js (hjs j' List.mem_cons_self)
      (fun i hi => hjs i (List.mem_cons_of_mem _ hi)) hr.2
    have hk := of_decide_eq_true (tripleIn_routeTriples _ ht)
    refine mem_saturate_of_mem _ _ _ card_le_of_tripleIn _ tripleIn_start
      (Finset.mem_biUnion.mpr ⟨_, ht, Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, (partnersB_iff E j j').mpr hr.1⟩, ?_⟩⟩)
      (decide_eq_true ⟨hj, hk.2.1, Finset.filter_subset _ _⟩)
    simp only [List.getLast_cons_cons]
    rfl

/-- **Every triple is that of a route**. -/
theorem exists_route_of_mem_routeTriples :
    ∀ t ∈ routeTriples E G J, ∃ js : List ι, t.1 ∈ J ∧ (∀ j' ∈ js, j' ∈ J) ∧
      IsRoute E t.1 js ∧ (t.1 :: js).getLast (List.cons_ne_nil t.1 js) = t.2.1 ∧
      routePairs E G t.1 js = t.2.2 := by
  refine forall_mem_saturate _ _ _ _ (fun s hs t ht _ => ?_) _ fun t ht => ?_
  · obtain ⟨t₀, ht₀, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hjJ, hp⟩ := Finset.mem_filter.mp hj
    obtain ⟨js, h₁, h₂, h₃, h₄, h₅⟩ := hs t₀ ht₀
    refine ⟨t₀.1 :: js, hjJ, fun i hi => ?_, ⟨(partnersB_iff E j t₀.1).mp hp, h₃⟩, ?_, ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact h₁
      · exact h₂ i hi
    · rw [List.getLast_cons_cons]
      exact h₄
    · change composePairs G (stepPairs E G j) (routePairs E G t₀.1 js) = _
      rw [h₅]
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨[], hj, fun _ h => absurd h List.not_mem_nil, trivial, rfl, rfl⟩

end Triples


/-! ## Deciding `H_d` -/

section HeightDecision

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- The symbol `b` and the symbols of the flows of the indices of `js`. -/
def flowSymbols (b : Symbol) (E : ι → Term Symbol × Term Symbol) (js : List ι) : List Symbol :=
  b :: js.flatMap fun j => symbols (E j).1 ++ symbols (E j).2

/-- The flows of the indices of `js` are over `flowSymbols b E js`. -/
theorem over_flowSymbols {js : List ι} {j : ι} (hj : j ∈ js) :
    Over (flowSymbols b E js) (E j).1 ∧ Over (flowSymbols b E js) (E j).2 :=
  ⟨fun _ hs => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, hj, List.mem_append_left _ hs⟩),
    fun _ hs => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, hj, List.mem_append_right _ hs⟩)⟩

variable [DecidableEq Symbol]

/-- Whether the index `j` of a one-symbol programme has a position on `R`: whether its literal at
the negative position is the negative literal of `b` with argument `E_j.1`. -/
def hasPositionB (P : ι → Clause Symbol) (b : Symbol) (E : ι → Term Symbol × Term Symbol)
    (negAt : ι → Nat) (j : ι) : Bool :=
  decide (literalAt P j (negAt j) = some ⟨.neg, b, (E j).1⟩)

/-- `hasPositionB` decides whether an index of a one-symbol programme has a position on `R`. -/
theorem OneSymbol.hasPositionB_iff (hP : OneSymbol P R b E negAt posAt) (j : ι) :
    hasPositionB P b E negAt j = true ↔ HasPosition P R j := by
  rw [hasPositionB, decide_eq_true_iff]
  exact ⟨fun h => ⟨negAt j, _, h, hP.mem⟩, hP.neg j⟩

/-- The indices of the list `idx` with a position on `R`. -/
def positionIndices (P : ι → Clause Symbol) (b : Symbol) (E : ι → Term Symbol × Term Symbol)
    (negAt : ι → Nat) (idx : List ι) : List ι :=
  idx.filter (hasPositionB P b E negAt)

/-- When `idx` lists every index, `positionIndices` lists those with a position on `R`. -/
theorem OneSymbol.mem_positionIndices (hP : OneSymbol P R b E negAt posAt) {idx : List ι}
    (hidx : ∀ j, j ∈ idx) {j : ι} : j ∈ positionIndices P b E negAt idx ↔ HasPosition P R j := by
  rw [positionIndices, List.mem_filter, hP.hasPositionB_iff]
  exact ⟨fun h => h.2, fun h => ⟨hidx j, h⟩⟩

variable [DecidableEq ι]

/-- **The check of `H_d`**: the route triples of the indices with a position, over the ground
values within height `d` over `b` and the symbols of the flows, pass `triplesCheck`. -/
def heightCheck (P : ι → Clause Symbol) (b : Symbol) (E : ι → Term Symbol × Term Symbol)
    (negAt : ι → Nat) (idx : List ι) (d : Nat) : Bool :=
  triplesCheck E (groundValues (flowSymbols b E (positionIndices P b E negAt idx)) d)
    (routeTriples E (groundValues (flowSymbols b E (positionIndices P b E negAt idx)) d)
      (positionIndices P b E negAt idx).toFinset)

/-- **The check of `H_d` is correct** (Proposition 7.5(2), RES-075, of Paper IV at main 1bc4e5e9,
for the one-symbol programmes being placed in Section 7.9): when `idx` lists every index,
`heightCheck` passes exactly when the programme satisfies `H_d` on `R`. -/
theorem OneSymbol.heightCheck_iff (hP : OneSymbol P R b E negAt posAt) {idx : List ι}
    (hidx : ∀ j, j ∈ idx) (d : Nat) :
    heightCheck P b E negAt idx d = true ↔ SatisfiesHeight P R d := by
  have hJ : ∀ j, j ∈ (positionIndices P b E negAt idx).toFinset ↔ HasPosition P R j := fun j => by
    rw [List.mem_toFinset]
    exact hP.mem_positionIndices hidx
  have hG : ∀ g ∈ groundValues (flowSymbols b E (positionIndices P b E negAt idx)) d,
      ∀ y, Term.Absent y g := fun g hg => (groundWithin_of_mem hg).1
  have hbS : b ∈ flowSymbols b E (positionIndices P b E negAt idx) := List.mem_cons_self
  have hS : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ∀ i ∈ j :: js, Over (flowSymbols b E (positionIndices P b E negAt idx)) (E i).1 ∧
        Over (flowSymbols b E (positionIndices P b E negAt idx)) (E i).2 :=
    fun j js hj hjs i hi => over_flowSymbols ((hP.mem_positionIndices hidx).mpr
      ((List.mem_cons.mp hi).elim (fun e => e ▸ hj) (hjs i)))
  have hroute : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ((∃ g g', valuePairs E (GroundWithin d) (j :: js) g g') ↔
        (routePairs E (groundValues (flowSymbols b E (positionIndices P b E negAt idx)) d)
          j js).Nonempty) := by
    intro j js hj hjs
    constructor
    · rintro ⟨g, g', h⟩
      exact ⟨_, (mem_routePairs hG j js _ _).mpr
        (valuePairs_project (fun t ht => project_mem_groundValues hbS ht) (hS j js hj hjs) h)⟩
    · rintro ⟨⟨g, g'⟩, h⟩
      exact ⟨g, g', valuePairs_mono E (fun t ht => groundWithin_of_mem ht)
        ((mem_routePairs hG j js g g').mp h)⟩
  have hcycle : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      ((∃ g, valuePairs E (GroundWithin d) (j :: js) g g) ↔
        ∃ g ∈ groundValues (flowSymbols b E (positionIndices P b E negAt idx)) d,
          (g, g) ∈ routePairs E (groundValues (flowSymbols b E (positionIndices P b E negAt idx)) d)
            j js) := by
    intro j js hj hjs
    constructor
    · rintro ⟨g, h⟩
      have h' := (mem_routePairs hG j js _ _).mpr
        (valuePairs_project (fun t ht => project_mem_groundValues hbS ht) (hS j js hj hjs) h)
      exact ⟨_, (Finset.mem_product.mp (routePairs_subset _ _ j js h')).1, h'⟩
    · rintro ⟨g, -, h⟩
      exact ⟨g, valuePairs_mono E (fun t ht => groundWithin_of_mem ht)
        ((mem_routePairs hG j js g g).mp h)⟩
  rw [hP.satisfiesHeight_iff_valuePairs, heightCheck, triplesCheck, decide_eq_true_iff]
  constructor
  · intro hc
    refine ⟨fun j js hj hjs hr => (hroute j js hj hjs).mpr ?_,
      fun j js hj hjs hr => (hcycle j js hj hjs).mpr ?_⟩
    · exact (hc _ (mem_routeTriples j js ((hJ j).mpr hj) (fun j' h => (hJ j').mpr (hjs j' h))
        hr)).1
    · exact (hc _ (mem_routeTriples j js ((hJ j).mpr hj) (fun j' h => (hJ j').mpr (hjs j' h))
        hr.1)).2 ((partnersB_iff E _ _).mpr hr.2)
  · rintro ⟨h₁, h₂⟩ t ht
    obtain ⟨js, hj, hjs, hr, hlast, hpairs⟩ := exists_route_of_mem_routeTriples t ht
    have hj' := (hJ _).mp hj
    have hjs' : ∀ j' ∈ js, HasPosition P R j' := fun j' h => (hJ j').mp (hjs j' h)
    rw [← hpairs]
    refine ⟨(hroute _ js hj' hjs').mp (h₁ _ js hj' hjs' hr), fun hp => ?_⟩
    rw [← hlast] at hp
    exact (hcycle _ js hj' hjs').mp (h₂ _ js hj' hjs' ⟨hr, (partnersB_iff E _ _).mp hp⟩)

/-- **`H_d` is decidable** for a one-symbol programme with finitely many indices, listed in
`idx` (Proposition 7.5(2), RES-075, of Paper IV at main 1bc4e5e9, read on this class): by
`heightCheck`, through `decidable_of_iff`. -/
def OneSymbol.decideSatisfiesHeight (hP : OneSymbol P R b E negAt posAt) {idx : List ι}
    (hidx : ∀ j, j ∈ idx) (d : Nat) : Decidable (SatisfiesHeight P R d) :=
  decidable_of_iff _ (hP.heightCheck_iff hidx d)

end HeightDecision

end Matchings
end Contraction
