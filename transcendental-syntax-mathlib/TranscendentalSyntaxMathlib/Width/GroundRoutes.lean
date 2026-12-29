import TranscendentalSyntaxMathlib.Width.RouteHeights

/-!
# Ground values along routes

`H_d` (Definition 7.2, RES-072, of Paper IV (Resources) at main 1bc4e5e9) for the one-symbol
programmes of `Width/RouteFlows.lean`, whose connected matchings are the matchings of the routes
(Section 7.9, "Two positions per index", being placed): a matching has a ground unifier within
height `d` exactly when ground values of height at most `d` can be put at the two arguments of
its instances, one step of a flow at each instance and each value passed on along each link.

* **Values along a word** (`ValueStep`, `valuePairs`): for a property `V` of values,
  `valuePairs E V w g g'` holds when there are values with `V` from `g` to `g'`, one step of the
  flow `E_j` of each letter `j` of `w` after the other. `GroundWithin d` is the property of the
  ground terms of height at most `d`. Values along a word are realized by its path, and the last
  of them has the property of the values (`GradedFlows.realizes_of_valuePairs`,
  `GradedFlows.valuePairs_last`).
* **`H_d` on the routes** (`OneSymbol.satisfiesHeight_iff_valuePairs`): a one-symbol programme
  satisfies `H_d` on `R` exactly when every route has ground values of height at most `d` along
  it, and every closed route has such values that end where they begin. From `H_d`, the values
  are those of a ground unifier of the matching of the route
  (`OneSymbol.values_of_satisfiesHeight`); conversely, a connected matching is the path of a
  route or the matching of a closed route, and the values along it give a unifier, made ground
  (`OneSymbol.satisfiesHeight_of_valuePairs`).

The closed routes are needed here only because the proof does not unroll a cycle: by
Proposition 7.5(1) (RES-075, Paper IV at main 1bc4e5e9), whose proof lifts a matching into its
tree covering, the matchings of the routes alone already decide `H_d`. `Width/ClosingValues.lean`
drops them, with no tree covering (`OneSymbol.satisfiesHeight_iff_routeValues`). This criterion is
the first step of the decision of `H_d` in `Width/HeightDecision.lean`.

Uses, from the core: `ResourceInteraction.programme`, `Edge`, `Order`, `order_exists`, `leftArg`,
`rightArg`, `leftArg_eq`, `rightArg_eq`, `neg_item`, `pos_item`, `readPath`, `read_equations`,
`read_solves_iff`; `ResourcePath.Path.cons`, `Path.realizes`; `Interaction.literal_eq_some`,
`moveOccurrence_inst`, `Reaches`; `slot`,
`unslot`, `unslot_slot`; `FiniteUnification.Solves`, `solves_cons_iff`; `ProtectedFork.height`;
`Term.subst_rename`. From this package: `Width/Matchings.lean` (`IsMatching`, `Connected`,
`admissible_iff`, `SatisfiesHeight`), `Width/RouteFlows.lean` (`OneSymbol`, `HasPosition`,
`toTwo`, `isMatching_toTwo`, `equations_toTwo`, `isMatching_fromTwo`, `equations_fromTwo`,
`literal_fromTwo`, `hasPosition_of_connected`, `connected_movePositions`,
`hasPosition_wordMatching`, `exists_of_literal_eq_some`), `Width/WordMatchings.lean`
(`flowsOn`, `wordMatching`, `admissible_wordMatching`, `order_wordMatching`,
`edge_wordMatching_iff`, `wordMatching_getElem?`, `read_solves_iff_cycle`,
`exists_word_of_order`, `isRoute_of_order`, `isClosedRoute_of_order`), `Width/ProgrammeWords.lean`
(`IsRoute`, `IsClosedRoute`, `Partners`, `pathOfWord`) and `Width/RouteHeights.lean`
(`satisfiesHeight_of_connected`, `OneSymbol.ground_of_values`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  ProtectedFork GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Values along a word -/

/-- A term is **ground within height `d`** when no variable occurs in it and its height is at
most `d`. -/
def GroundWithin (d : Nat) (g : Term Symbol) : Prop :=
  (∀ y, Term.Absent y g) ∧ height g ≤ d

/-- A term under a substitution whose values are ground is ground. -/
theorem absent_subst_of_ground {σ : Nat → Term Symbol} (hσ : ∀ x y, Term.Absent y (σ x))
    (y : Nat) : ∀ t : Term Symbol, Term.Absent y (t.subst σ)
  | .var x => hσ x y
  | .symbol _ => trivial
  | .pair a b => ⟨absent_subst_of_ground hσ y a, absent_subst_of_ground hσ y b⟩

/-- **One step of values**: `g` and `g'` have the property `V`, and they are the two arguments
of one instance of the flow `E j`. -/
def ValueStep (E : ι → Term Symbol × Term Symbol) (V : Term Symbol → Prop) (j : ι)
    (g g' : Term Symbol) : Prop :=
  V g ∧ V g' ∧ ∃ τ : Nat → Term Symbol, (E j).1.subst τ = g ∧ (E j).2.subst τ = g'

/-- **Values along a word**: `valuePairs E V w g g'` when there are values with the property
`V` from `g` to `g'`, one step of the flow of each letter of `w` after the other. -/
def valuePairs (E : ι → Term Symbol × Term Symbol) (V : Term Symbol → Prop) :
    List ι → Term Symbol → Term Symbol → Prop
  | [] => fun g g' => g = g'
  | j :: js => fun g g'' => ∃ g', ValueStep E V j g g' ∧ valuePairs E V js g' g''

/-- Values along a word keep along it any property that their own property gives. -/
theorem valuePairs_mono (E : ι → Term Symbol × Term Symbol) {V V' : Term Symbol → Prop}
    (hV : ∀ t, V t → V' t) :
    ∀ {w : List ι} {g g' : Term Symbol}, valuePairs E V w g g' → valuePairs E V' w g g'
  | [], _, _, h => h
  | _ :: _, _, _, ⟨g₁, ⟨h₁, h₂, hτ⟩, hrest⟩ =>
    ⟨g₁, ⟨hV _ h₁, hV _ h₂, hτ⟩, valuePairs_mono E hV hrest⟩

/-- Values with a step at each letter, each ending where the next begins, are values along the
word. -/
theorem valuePairs_of_values (E : ι → Term Symbol × Term Symbol) (V : Term Symbol → Prop) :
    ∀ (j : ι) (js : List ι) (l r : Nat → Term Symbol),
      (∀ k i, (j :: js)[k]? = some i → ValueStep E V i (l k) (r k)) →
      (∀ k < js.length, r k = l (k + 1)) → valuePairs E V (j :: js) (l 0) (r js.length)
  | j, [], l, r, hs, _ => ⟨r 0, hs 0 j rfl, rfl⟩
  | j, j' :: js, l, r, hs, he => by
    refine ⟨r 0, hs 0 j rfl, ?_⟩
    rw [he 0 (by simp)]
    have h := valuePairs_of_values E V j' js (fun k => l (k + 1)) (fun k => r (k + 1))
      (fun k i hi => hs (k + 1) i (by simpa using hi))
      (fun k hk => he (k + 1) (by simp; omega))
    simpa using h

/-- Values along a word give values with a step at each letter, each ending where the next
begins. -/
theorem values_of_valuePairs (E : ι → Term Symbol × Term Symbol) (V : Term Symbol → Prop) :
    ∀ (j : ι) (js : List ι) (g g' : Term Symbol), valuePairs E V (j :: js) g g' →
      ∃ l r : Nat → Term Symbol, l 0 = g ∧ r js.length = g' ∧
        (∀ k i, (j :: js)[k]? = some i → ValueStep E V i (l k) (r k)) ∧
        ∀ k < js.length, r k = l (k + 1)
  | j, [], g, g', ⟨g₁, hs, he⟩ => by
    refine ⟨fun _ => g, fun _ => g₁, rfl, he, fun k i hi => ?_, fun k hk => absurd hk (by simp)⟩
    cases k with
    | zero =>
      cases hi
      exact hs
    | succ k => simp at hi
  | j, j' :: js, g, g', ⟨g₁, hs, hrest⟩ => by
    obtain ⟨l, r, hl, hr, hst, he⟩ := values_of_valuePairs E V j' js g₁ g' hrest
    refine ⟨fun k => if k = 0 then g else l (k - 1), fun k => if k = 0 then g₁ else r (k - 1),
      by simp, by simpa using hr, fun k i hi => ?_, fun k hk => ?_⟩
    · cases k with
      | zero =>
        cases hi
        simpa using hs
      | succ k => simpa using hst k i (by simpa using hi)
    · cases k with
      | zero => simp [hl]
      | succ k => simpa using he k (by simp at hk; omega)

/-- In a matching with no link, an instance is reached only from itself. -/
theorem reaches_of_links_nil {Γ : TranscendentalSyntax.Interaction ι} (hlinks : Γ.links = [])
    {m n : Nat} (h : Γ.Reaches m n) : m = n := by
  induction h with
  | refl => rfl
  | tail _ hadj _ =>
    obtain ⟨l, hl, -⟩ := hadj
    rw [hlinks] at hl
    cases hl

/-! ## One-symbol programmes -/

section OneSymbol

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **The values of the matching of a route under `H_d`**: under `H_d`, the matching of a route,
closed when `closed` holds, has a ground unifier whose values at the two arguments of its
instances, in order, are steps of ground values within height `d`, each ending where the next
begins, and, when the route is closed, the last ending where the first begins. -/
theorem OneSymbol.values_of_satisfiesHeight (hP : OneSymbol P R b E negAt posAt) {d : Nat}
    (hd : SatisfiesHeight P R d) {j : ι} {js : List ι} (hj : HasPosition P R j)
    (hjs : ∀ j' ∈ js, HasPosition P R j') {closed : Bool} (hr : IsRoute E j js)
    (hc : closed = true → Partners E ((j :: js).getLast (List.cons_ne_nil j js)) j) :
    ∃ l r : Nat → Term Symbol,
      (∀ k i, (j :: js)[k]? = some i → ValueStep E (GroundWithin d) i (l k) (r k)) ∧
      (∀ k < js.length, r k = l (k + 1)) ∧ (closed = true → r js.length = l 0) := by
  have ha := admissible_wordMatching (A := R) (closed := closed) hP.mem hr hc
  have hm := (admissible_iff.1 ha).1
  have hpos := hasPosition_wordMatching (closed := closed) hj hjs
  obtain ⟨σ, hσ, hg, hh⟩ := hd _ (hP.isMatching_fromTwo hpos hm)
  rw [hP.equations_fromTwo hpos hm] at hσ
  have hx := order_wordMatching j js closed
  have hs : Solves (readPath (leftArg (flowsOn b E) (wordMatching j js closed))
        (rightArg (flowsOn b E) (wordMatching j js closed)) id 0 js.length).equations σ ∧
      (closed = true → (rightArg (flowsOn b E) (wordMatching j js closed) js.length).subst σ =
        (leftArg (flowsOn b E) (wordMatching j js closed) 0).subst σ) := by
    cases closed with
    | false =>
      refine ⟨(read_solves_iff hx ha (fun he => ?_) σ).mp hσ, fun h => absurd h Bool.false_ne_true⟩
      simpa using edge_wordMatching_iff.mp he
    | true =>
      have h := (read_solves_iff_cycle hx ha (edge_wordMatching_iff.mpr (Or.inr ⟨rfl, rfl, rfl⟩))
        σ).mp hσ
      rw [solves_cons_iff] at h
      exact ⟨h.2, fun _ => h.1⟩
  refine ⟨fun k => (leftArg (flowsOn b E) (wordMatching j js closed) k).subst σ,
    fun k => (rightArg (flowsOn b E) (wordMatching j js closed) k).subst σ, fun k i hk => ?_,
    fun k hk => ?_, fun h => hs.2 h⟩
  · have hi : (wordMatching j js closed).instances[k]? = some i := by
      rw [wordMatching_getElem?, hk]
    beta_reduce
    have hl := Interaction.literal_eq_some.mpr (neg_item (F := flowsOn b E) hi)
    have hr' := Interaction.literal_eq_some.mpr (pos_item (F := flowsOn b E) hi)
    have h₁ := hh _ _ (hP.literal_fromTwo hpos hl) hP.mem
    have h₂ := hh _ _ (hP.literal_fromTwo hpos hr') hP.mem
    simp only [Interaction.moveOccurrence_inst] at h₁ h₂
    rw [leftArg_eq hi, rightArg_eq hi]
    refine ⟨⟨fun y => absent_subst_of_ground hg y _, h₁⟩,
      ⟨fun y => absent_subst_of_ground hg y _, h₂⟩, fun y => σ (slot k y), ?_, ?_⟩
    · rw [Term.subst_rename]
      rfl
    · rw [Term.subst_rename]
      rfl
  · exact hs.1 _ ((read_equations _ _ id 0 js.length _).mpr ⟨k, by omega, by omega, rfl⟩)

/-- **`H_d` from ground values along the routes**: when every route has ground values within
height `d` along it, and every closed route has such values that end where they begin, every
matching has a ground unifier under which every argument on `R` has height at most `d`. -/
theorem OneSymbol.satisfiesHeight_of_valuePairs (hP : OneSymbol P R b E negAt posAt) {d : Nat}
    (hroute : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
      ∃ g g', valuePairs E (GroundWithin d) (j :: js) g g')
    (hcycle : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      IsClosedRoute E j js → ∃ g, valuePairs E (GroundWithin d) (j :: js) g g) :
    SatisfiesHeight P R d := by
  classical
  refine satisfiesHeight_of_connected b fun Γ hΓ hc => ?_
  by_cases hall : ∀ (n : Nat) i, Γ.instances[n]? = some i → HasPosition P R i
  · have ha : (Γ.movePositions (toTwo negAt)).Admissible (programme (flowsOn b E)) R :=
      admissible_iff.2 ⟨hP.isMatching_toTwo hP.mem hΓ, connected_movePositions hc⟩
    obtain ⟨d', x, hx⟩ := order_exists ha
    obtain ⟨j, js, hl, hj, hw⟩ := exists_word_of_order hx
    have hj' : HasPosition P R j := hall _ _ (by simpa using hj)
    have hjs : ∀ j' ∈ js, HasPosition P R j' := by
      intro j' hj'
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hj'
      have hkd : k < d' := hl ▸ (List.getElem?_eq_some_iff.mp hk).1
      exact hall _ _ (by simpa [hk] using hw k hkd)
    have hword : ∀ k ≤ d', (Γ.movePositions (toTwo negAt)).instances[x k]? = (j :: js)[k]? := by
      intro k hk
      cases k with
      | zero => simpa using hj
      | succ k =>
        have h := hw k (by omega)
        rw [show 0 + 1 + k = k + 1 by omega] at h
        rw [h]
        rfl
    have hsome : ∀ k ≤ d', ∃ i, (j :: js)[k]? = some i := fun k hk =>
      ⟨(j :: js)[k]'(by simp; omega), List.getElem?_eq_getElem _⟩
    obtain ⟨l, r, hst, heq, hclose⟩ : ∃ l r : Nat → Term Symbol,
        (∀ k i, (j :: js)[k]? = some i → ValueStep E (GroundWithin d) i (l k) (r k)) ∧
        (∀ k < js.length, r k = l (k + 1)) ∧
        (Edge (Γ.movePositions (toTwo negAt)) (x d') (x 0) → r js.length = l 0) := by
      by_cases he : Edge (Γ.movePositions (toTwo negAt)) (x d') (x 0)
      · obtain ⟨g, hg⟩ := hcycle j js hj' hjs (isClosedRoute_of_order hx ha he hl hj hw)
        obtain ⟨l, r, hl0, hrn, hst, heq⟩ := values_of_valuePairs E _ j js g g hg
        exact ⟨l, r, hst, heq, fun _ => hrn.trans hl0.symm⟩
      · obtain ⟨g, g', hg⟩ := hroute j js hj' hjs (isRoute_of_order hx ha hl hj hw)
        obtain ⟨l, r, -, -, hst, heq⟩ := values_of_valuePairs E _ j js g g' hg
        exact ⟨l, r, hst, heq, fun h => absurd h he⟩
    have hτ : ∀ m, ∃ τ : Nat → Term Symbol, ∀ k ≤ d', x k = m → ∀ i, (j :: js)[k]? = some i →
        (E i).1.subst τ = l k ∧ (E i).2.subst τ = r k := by
      intro m
      by_cases hm : ∃ k ≤ d', x k = m
      · obtain ⟨k, hk, rfl⟩ := hm
        obtain ⟨i, hi⟩ := hsome k hk
        obtain ⟨τ, h₁, h₂⟩ := (hst k i hi).2.2
        refine ⟨τ, fun k' hk' he i' hi' => ?_⟩
        obtain rfl := hx.1.2.1 _ hk' _ hk he
        rw [hi] at hi'
        cases hi'
        exact ⟨h₁, h₂⟩
      · exact ⟨fun _ => .symbol b, fun k hk he => absurd ⟨k, hk, he⟩ hm⟩
    let τ : Nat → Nat → Term Symbol := fun m => Classical.choose (hτ m)
    have hτspec := fun m => Classical.choose_spec (hτ m)
    let ρ : Nat → Term Symbol := fun z =>
      match unslot z with
      | some (m, y) => τ m y
      | none => .symbol b
    have hρ : ∀ m y, ρ (slot m y) = τ m y := by
      intro m y
      simp only [ρ, unslot_slot]
    have hleft : ∀ k ≤ d', (leftArg (flowsOn b E) (Γ.movePositions (toTwo negAt)) (x k)).subst ρ =
        l k := by
      intro k hk
      obtain ⟨i, hi⟩ := hsome k hk
      rw [leftArg_eq ((hword k hk).trans hi), Term.subst_rename]
      have he : (fun y => ρ (slot (x k) y)) = τ (x k) := funext (hρ (x k))
      rw [he]
      exact (hτspec (x k) k hk rfl i hi).1
    have hright : ∀ k ≤ d',
        (rightArg (flowsOn b E) (Γ.movePositions (toTwo negAt)) (x k)).subst ρ = r k := by
      intro k hk
      obtain ⟨i, hi⟩ := hsome k hk
      rw [rightArg_eq ((hword k hk).trans hi), Term.subst_rename]
      have he : (fun y => ρ (slot (x k) y)) = τ (x k) := funext (hρ (x k))
      rw [he]
      exact (hτspec (x k) k hk rfl i hi).2
    have hread : Solves (readPath (leftArg (flowsOn b E) (Γ.movePositions (toTwo negAt)))
        (rightArg (flowsOn b E) (Γ.movePositions (toTwo negAt))) x 0 d').equations ρ := by
      intro q hq
      obtain ⟨i, _, hi, rfl⟩ := (read_equations _ _ x 0 d' q).mp hq
      change (rightArg _ _ (x i)).subst ρ = (leftArg _ _ (x (i + 1))).subst ρ
      rw [hright i (by omega), hleft (i + 1) (by omega)]
      exact heq i (by omega)
    have hsol : Solves ((Γ.movePositions (toTwo negAt)).equations (programme (flowsOn b E))) ρ := by
      by_cases he : Edge (Γ.movePositions (toTwo negAt)) (x d') (x 0)
      · refine (read_solves_iff_cycle hx ha he ρ).mpr ?_
        rw [solves_cons_iff]
        refine ⟨?_, hread⟩
        rw [hright d' (Nat.le_refl _), hleft 0 (Nat.zero_le _), ← hl]
        exact hclose he
      · exact (read_solves_iff hx ha he ρ).mpr hread
    rw [hP.equations_toTwo hΓ] at hsol
    refine hP.ground_of_values hx hsol fun k hk => ?_
    rw [hleft k hk, hright k hk]
    obtain ⟨i, hi⟩ := hsome k hk
    have h := hst k i hi
    exact ⟨h.1.2, h.2.1.2⟩
  · have hex : ∃ (n : Nat) (i : ι), Γ.instances[n]? = some i ∧ ¬ HasPosition P R i := by
      by_contra hne
      exact hall fun n i hi => Classical.byContradiction fun hp => hne ⟨n, i, hi, hp⟩
    obtain ⟨n, i, hi, hni⟩ := hex
    have hlinks : Γ.links = [] := by
      cases hls : Γ.links with
      | nil => rfl
      | cons l₀ ls =>
        exact absurd (hasPosition_of_connected hΓ hc (l₀ := l₀)
          (by rw [hls]; exact List.mem_cons_self) n i hi) hni
    refine ⟨fun _ => .symbol b, fun e he => ?_, fun _ _ => trivial, fun o a ha hR => ?_⟩
    · simp [Interaction.equations, hlinks] at he
    · exfalso
      obtain ⟨i', hi', hai⟩ := exists_of_literal_eq_some ha
      have hn : n < Γ.instances.length := (List.getElem?_eq_some_iff.mp hi).1
      have ho : o.inst < Γ.instances.length := (List.getElem?_eq_some_iff.mp hi').1
      have e₁ := reaches_of_links_nil hlinks (hc.2 n hn)
      have e₂ := reaches_of_links_nil hlinks (hc.2 o.inst ho)
      rw [← e₂, e₁, hi] at hi'
      cases hi'
      exact hni ⟨o.pos, a, hai, hR⟩

/-- **`H_d` on the routes, by ground values** (Definition 7.2, RES-072, of Paper IV at main
1bc4e5e9, read on the one-symbol programmes being placed in Paper IV Section 7.9): a one-symbol
programme satisfies `H_d` on `R` exactly when every route has ground values within height `d`
along it, and every closed route has such values that end where they begin. -/
theorem OneSymbol.satisfiesHeight_iff_valuePairs (hP : OneSymbol P R b E negAt posAt) {d : Nat} :
    SatisfiesHeight P R d ↔
      (∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
        ∃ g g', valuePairs E (GroundWithin d) (j :: js) g g') ∧
      (∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsClosedRoute E j js →
        ∃ g, valuePairs E (GroundWithin d) (j :: js) g g) := by
  constructor
  · intro hd
    refine ⟨fun j js hj hjs hr => ?_, fun j js hj hjs hr => ?_⟩
    · obtain ⟨l, r, hst, heq, -⟩ := hP.values_of_satisfiesHeight hd hj hjs (closed := false) hr
        (fun h => absurd h Bool.false_ne_true)
      exact ⟨_, _, valuePairs_of_values E _ j js l r hst heq⟩
    · obtain ⟨l, r, hst, heq, hcl⟩ := hP.values_of_satisfiesHeight hd hj hjs (closed := true)
        hr.1 (fun _ => hr.2)
      have h := valuePairs_of_values E _ j js l r hst heq
      rw [hcl rfl] at h
      exact ⟨_, h⟩
  · rintro ⟨h₁, h₂⟩
    exact hP.satisfiesHeight_of_valuePairs h₁ h₂

end OneSymbol

end Matchings

namespace GradedFlows

open TranscendentalSyntax ResourcePath

variable {Symbol : Type*} {ι : Type*}

/-- **Values along a word are realized by its path.** -/
theorem realizes_of_valuePairs {E : ι → Term Symbol × Term Symbol} {V : Term Symbol → Prop} :
    ∀ (j : ι) (js : List ι) {g g' : Term Symbol}, Matchings.valuePairs E V (j :: js) g g' →
      (pathOfWord E j js).realizes g g'
  | _, [], _, _, ⟨_, ⟨_, _, τ, h₁, h₂⟩, he⟩ => ⟨τ, h₁, h₂.trans he⟩
  | j, j' :: js, _, _, ⟨_, ⟨_, _, τ, h₁, h₂⟩, hrest⟩ => by
    change (Path.cons (E j).1 (E j).2 (pathOfWord E j' js)).realizes _ _
    refine ⟨τ, h₁, ?_⟩
    rw [h₂]
    exact realizes_of_valuePairs j' js hrest

/-- The last of the values along a word has the property of the values. -/
theorem valuePairs_last {E : ι → Term Symbol × Term Symbol} {V : Term Symbol → Prop} :
    ∀ (j : ι) (js : List ι) {g g' : Term Symbol}, Matchings.valuePairs E V (j :: js) g g' → V g'
  | _, [], _, _, ⟨_, ⟨_, h, _⟩, he⟩ => he ▸ h
  | _, j' :: js, _, _, ⟨_, _, hrest⟩ => valuePairs_last j' js hrest

end GradedFlows
end Contraction
