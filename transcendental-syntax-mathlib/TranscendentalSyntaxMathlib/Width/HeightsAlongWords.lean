import TranscendentalSyntaxMathlib.Width.ClosingValues
import TranscendentalSyntaxMathlib.Width.MachineLeastHeights
import TranscendentalSyntaxMathlib.Width.OrderValues
import TranscendentalSyntaxMathlib.Width.PathValues
import TranscendentalSyntaxMathlib.Width.RouteHeights

/-!
# Heights along words

Lemma A.34 "Heights along words" (RES-303) of Paper IV (Resources), Appendix A.6 ("Two positions
per index"), for the one-symbol programmes of `Width/RouteFlows.lean`: "P satisfies H_d on R
exactly when the flow of every word is defined and its arguments have height at most d once
their variables are sent to nil, and so has the term B_1[σ] for every word w_1 w_2 made of two
words, with flows [b⁻(A_1), b⁺(B_1)] and [b⁻(A_2), b⁺(B_2)] renamed apart, and a principal
unifier σ of B_1 ≐ A_2" (`OneSymbol.satisfiesHeight_iff_heights_along_words`). Its two parts are
the lemma's two conditions, on the words and on the links between two words.

* **The words, under `H_d`**: a route has ground values within height `d` along it
  (`OneSymbol.satisfiesHeight_iff_routeValues`), which its path realizes
  (`realizes_of_valuePairs`), so its flow is defined; the arguments of its flows have height at
  most `d` (`OneSymbol.route_flows_height_le`).
* **The links, under `H_d`**: two words whose flows have ends that unify, renamed apart, make one
  route (`isRoute_append_of_closes`). Its ground values within height `d` split at the link
  (`valuePairs_append`), where the value is a common instance of the two ends
  (`instance_link_of_realizes`), so an instance of `B_1[σ]`, which is no higher.
* **`H_d` from the two conditions** (`OneSymbol.satisfiesHeight_of_heights_along_words`): only the
  routes count. The matching of a route is solvable, as its flow is defined. Under a principal
  unifier, its ends take values no higher than the arguments of its flow, and each link a value
  no higher than `B_1[σ]` for the words before and after the link (`path_values_le_of_links`,
  `height_link_le_of_value`): as the proof in the paper says, every ground unifier is an instance
  of the principal one. Sending every variable to `b` makes these values ground.

Readings:
* (R1) "Word" is read as a route of indices with a position on `R`, a word each of whose indices
  is followed by a partner (`IsRoute`, `Partners`): Section 7.9 reads a word "as the route of the
  steps from the negative position to the positive one, when it is a route" (s7-fragments.tex
  1524). A word that is not a route has no flow (`isRoute_of_realizes`), so "the flow of every
  word is defined" is read over the routes.
* (R2) "Once their variables are sent to nil": Lean's `height` counts a variable as `0`, as it
  counts a symbol, so it is the height once every variable is sent to a symbol
  (`Unifiers.height_subst_symbol`); `b` plays `nil`.
* (R3) "Every word w_1 w_2 made of two words" is read as any two words whose flows have ends that
  unify once renamed apart. Then `w_1 w_2` is a route: a principal `σ` makes its path realize a
  pair (`isRoute_append_of_closes`). So the paper's quantifier over the words `w_1 w_2` and the
  one here agree, and `w_1` and `w_2` need no route hypothesis, as words with flows are routes.
* (R4) "Renamed apart" renames `B_1` by the slot `0` and `A_2` by the slot `1`. "A principal
  unifier σ" is read as every principal unifier, and both directions hold for each one: `H_d`
  bounds `B_1[σ]` for every principal `σ`, and the converse asks the bound for one principal `σ`
  of each two words whose ends unify (`OneSymbol.satisfiesHeight_of_heights_along_words`).

Uses, from the core: `ResourceInteraction.Edge`, `leftArg`, `rightArg`, `leftArg_eq`,
`rightArg_eq`, `readPath`, `read_equations`, `read_solves_iff`, `read_interaction_fresh`;
`ResourceClosure.principal_exists`; `ResourcePath.Path` with `realizes`,
`Path.solves_of_realizes` and `height_le_subst`; `FiniteUnification.Solves`, `Principal`,
`FactorsThrough` and `FactorsThrough.subst_eq`; `GroundBasis.Instance`; `ProtectedFork.height`;
`Clause`; `Interaction.instances`; `Term` with `pair`, `symbol`, `subst` and `rename`,
`Term.pair.inj`, `Term.subst_comp`, `Term.subst_pair` and `Term.subst_rename`; `slot`, `unslot`
and `unslot_slot`. From this package: `Width/RouteFlows.lean` (`OneSymbol`, `OneSymbol.mem`,
`HasPosition`, `hasPosition_wordMatching`), `Width/ClosingValues.lean`
(`OneSymbol.satisfiesHeight_iff_routeValues`), `Width/RouteHeights.lean`
(`OneSymbol.route_flows_height_le`), `Width/GroundRoutes.lean` (`valuePairs`, `GroundWithin`,
`ValueStep`, `valuePairs_of_values`), `Width/MachineLeastHeights.lean` (`realizes_of_valuePairs`,
`valuePairs_last`), `Width/OrderValues.lean` (`path_values_le_of_links`, `route_of_read`),
`Width/PathValues.lean` (`closes_link`, `height_link_le_of_value`, `flowOf_rename_slot`),
`Width/WordMatchings.lean` (`wordMatching`, `admissible_wordMatching`, `order_wordMatching`,
`edge_wordMatching_iff`, `wordMatching_getElem?`, `word_of_wordMatching`, `renamed_readPath`,
`flowsOn`, `flowPairs_flowsOn`), `Width/RenamingApart.lean` (`realizes_of_renamed`),
`Width/ProgrammeWords.lean` (`IsRoute`, `pathOfWord`, `pathOfWord_append`,
`isRoute_of_realizes`), `Width/SharedValues.lean` (`FlowOf`, `realizes_of_flowOf`,
`exists_flowOf_of_realizes`), `Width/DisjointFlows.lean` (`realizes_appendPath`),
`Width/ClosingRotation.lean` (`Closes`), `Unification/UnifierHeight.lean`
(`Unifiers.height_subst_symbol`, `Unifiers.absent_subst_symbol`) and `Width/Matchings.lean`
(`SatisfiesHeight`). From Mathlib: `LE.le.trans`. From Lean's library, besides its types with
their constructors and fields and the rules of equality and of the connectives: `id`,
`List.length`, `Option.map`, `Bool.false_ne_true`, `List.mem_append`, `List.mem_cons`,
`List.mem_singleton`, `List.mem_singleton_self`, `List.getElem?_eq_some_iff` and
`List.length_cons`.
-/

universe u v

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath FiniteUnification GroundBasis ProtectedFork

variable {Symbol : Type u} {ι : Type v}

/-- **The value at a link is a common instance of the two arguments there**: when a path `q`
realizes `(x, v)` and a path `r` realizes `(v, y)`, the term `v` is an instance, under one
substitution, of the right argument `b` of a flow `[a, b]` of `q` and of the left argument `c` of
a flow `[c, e]` of `r`, renamed apart (as in the proof of `closes_link`). -/
theorem instance_link_of_realizes {q r : Path Symbol} {a b c e x v y : Term Symbol}
    (hq : FlowOf q a b) (hr : FlowOf r c e) (hqv : q.realizes x v) (hrv : r.realizes v y) :
    Instance (.pair v v) (.pair (b.rename (slot 0)) (c.rename (slot 1))) := by
  obtain ⟨τ₁, hτ₁⟩ := (flowOf_rename_slot hq 0 _ _).mpr hqv
  obtain ⟨τ₂, hτ₂⟩ := (flowOf_rename_slot hr 1 _ _).mpr hrv
  rw [Term.subst_pair] at hτ₁ hτ₂
  classical
  let τ : Nat → Term Symbol := fun z =>
    if (unslot z).map Prod.fst = some 0 then τ₁ z else τ₂ z
  have hb : (b.rename (slot 0)).subst τ = (b.rename (slot 0)).subst τ₁ := by
    simp only [Term.subst_rename]
    congr 1
    funext z
    simp [τ, unslot_slot]
  have hc : (c.rename (slot 1)).subst τ = (c.rename (slot 1)).subst τ₂ := by
    simp only [Term.subst_rename]
    congr 1
    funext z
    simp [τ, unslot_slot]
  exact ⟨τ, by rw [Term.subst_pair, hb, hc, (Term.pair.inj hτ₁).2, (Term.pair.inj hτ₂).1]⟩

/-- **Two words whose flows have ends that unify make a route** (reading (R3) of Lemma A.34,
RES-303): if `[a₁, b₁]` is a flow of the word `j js` and `[a₂, b₂]` one of the word `j₂ js₂`,
and `b₁` and `a₂`, renamed apart, unify, the path of the word `j js j₂ js₂` realizes a pair, so
that word is a route. -/
theorem isRoute_append_of_closes {E : ι → Term Symbol × Term Symbol} {j j₂ : ι}
    {js js₂ : List ι} {a₁ b₁ a₂ b₂ : Term Symbol} (hf₁ : FlowOf (pathOfWord E j js) a₁ b₁)
    (hf₂ : FlowOf (pathOfWord E j₂ js₂) a₂ b₂)
    (hc : Closes (b₁.rename (slot 0)) (a₂.rename (slot 1))) :
    IsRoute E j (js ++ j₂ :: js₂) := by
  obtain ⟨σ, hσ⟩ := hc
  refine isRoute_of_realizes E j _ ((a₁.rename (slot 0)).subst σ)
    ((b₂.rename (slot 1)).subst σ) ?_
  rw [pathOfWord_append, realizes_appendPath]
  refine ⟨(b₁.rename (slot 0)).subst σ, (flowOf_rename_slot hf₁ 0 _ _).mp ⟨σ, ?_⟩,
    (flowOf_rename_slot hf₂ 1 _ _).mp ⟨σ, ?_⟩⟩
  · rw [Term.subst_pair]
  · rw [Term.subst_pair, hσ]

end GradedFlows

namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction FiniteUnification GroundBasis
  ProtectedFork GradedFlows

variable {Symbol : Type u} {ι : Type v}

/-- **Values along two words one after the other** split at the end of the first: values along
`w ++ w'` are values along `w` and then along `w'`, through a common value. -/
theorem valuePairs_append {E : ι → Term Symbol × Term Symbol} {V : Term Symbol → Prop} :
    ∀ (w w' : List ι) {g g'' : Term Symbol}, valuePairs E V (w ++ w') g g'' →
      ∃ g', valuePairs E V w g g' ∧ valuePairs E V w' g' g''
  | [], _, _, _, h => ⟨_, rfl, h⟩
  | _ :: w, w', _, _, ⟨g₁, hs₁, hw⟩ => by
    obtain ⟨g', hw', hw''⟩ := valuePairs_append w w' hw
    exact ⟨g', ⟨g₁, hs₁, hw'⟩, hw''⟩

section OneSymbol

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **`H_d` from the heights along the words** (Lemma A.34 "Heights along words", RES-303, Paper
IV Appendix A.6, its converse): a one-symbol programme satisfies `H_d` on `R` when every route of
indices with a position on `R` has a flow, whose arguments have height at most `d`, and when, for
any two such words with flows `[a₁, b₁]` and `[a₂, b₂]` whose ends `b₁` and `a₂` unify once
renamed apart, one principal unifier `σ` gives `b₁` a height at most `d`. -/
theorem OneSymbol.satisfiesHeight_of_heights_along_words (hP : OneSymbol P R b E negAt posAt)
    {d : Nat}
    (hw : ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
      (∃ u u', FlowOf (pathOfWord E j js) u u') ∧
        ∀ u u', FlowOf (pathOfWord E j js) u u' → height u ≤ d ∧ height u' ≤ d)
    (hl : ∀ j js j₂ js₂, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
      HasPosition P R j₂ → (∀ j' ∈ js₂, HasPosition P R j') →
      ∀ a₁ b₁ a₂ b₂ : Term Symbol, FlowOf (pathOfWord E j js) a₁ b₁ →
        FlowOf (pathOfWord E j₂ js₂) a₂ b₂ → Closes (b₁.rename (slot 0)) (a₂.rename (slot 1)) →
          ∃ σ, Principal [(b₁.rename (slot 0), a₂.rename (slot 1))] σ ∧
            height ((b₁.rename (slot 0)).subst σ) ≤ d) :
    SatisfiesHeight P R d := by
  rw [hP.satisfiesHeight_iff_routeValues]
  intro j js hj hjs hr
  have ha := admissible_wordMatching (A := R) (closed := false) hP.mem hr
    (fun h => absurd h Bool.false_ne_true)
  have hpos := hasPosition_wordMatching (closed := false) hj hjs
  have hx := order_wordMatching j js false
  have hnc : ¬ Edge (wordMatching j js false) (id js.length) (id 0) := fun he => by
    simpa using edge_wordMatching_iff.mp he
  obtain ⟨⟨u, u', hf⟩, -⟩ := hw j js hj hjs hr
  have hren := renamed_readPath (F := flowsOn b E) js.length 0 j js rfl rfl
    (word_of_wordMatching j js false)
  obtain ⟨ρ, hρ, -⟩ := Path.solves_of_realizes _ (read_interaction_fresh (F := flowsOn b E) hx)
    ((realizes_of_renamed hren u u').mp (realizes_of_flowOf hf))
  obtain ⟨θ, hθ⟩ := ResourceClosure.principal_exists ⟨ρ, (read_solves_iff hx ha hnc ρ).mpr hρ⟩
  have hparts : ∀ s e, s + e ≤ js.length → ∀ c c', FlowOf
      (readPath (leftArg (flowsOn b E) (wordMatching j js false))
        (rightArg (flowsOn b E) (wordMatching j js false)) id s e) c c' →
      ∃ (j' : ι) (js' : List ι), HasPosition P R j' ∧ (∀ i ∈ js', HasPosition P R i) ∧
        IsRoute E j' js' ∧ FlowOf (pathOfWord E j' js') c c' := by
    intro s e hse c c' hc
    obtain ⟨j', js', hj', hjs', hr', hc'⟩ := route_of_read hpos ha hx hse hc
    rw [flowPairs_flowsOn] at hr' hc'
    exact ⟨j', js', hj', hjs', hr', hc'⟩
  have hv := path_values_le_of_links hx ha hnc hθ
    (fun t t' => Closes (t.rename (slot 0)) (t'.rename (slot 1)) →
      ∃ σ, Principal [(t.rename (slot 0), t'.rename (slot 1))] σ ∧
        height ((t.rename (slot 0)).subst σ) ≤ d)
    (fun _ _ _ _ t t' _ hs hp hab hce hB => by
      obtain ⟨σ, hσ, hσd⟩ := hB (closes_link hp.1 hab hce)
      have he : (t.rename (slot 0)).subst σ = (t'.rename (slot 1)).subst σ :=
        hσ.1 _ (List.mem_singleton_self _)
      have hvσ : Instance (.pair ((t.rename (slot 0)).subst σ) ((t.rename (slot 0)).subst σ))
          (.pair (t.rename (slot 0)) (t'.rename (slot 1))) :=
        ⟨σ, by rw [Term.subst_pair, ← he]⟩
      exact (height_link_le_of_value hs hp hab hce hvσ).trans hσd)
    (fun c c' hc => by
      obtain ⟨j', js', hj', hjs', hr', hc'⟩ := hparts 0 js.length (by omega) c c' hc
      exact (hw j' js' hj' hjs' hr').2 c c' hc')
    (fun k hk _ _ _ _ hab hce => by
      obtain ⟨j₁, js₁, hj₁, hjs₁, -, hf₁⟩ := hparts 0 k (by omega) _ _ hab
      obtain ⟨j₂, js₂, hj₂, hjs₂, -, hf₂⟩ :=
        hparts (k + 1) (js.length - k - 1) (by omega) _ _ hce
      exact hl j₁ js₁ j₂ js₂ hj₁ hjs₁ hj₂ hjs₂ _ _ _ _ hf₁ hf₂)
  have hs := (read_solves_iff hx ha hnc θ).mp hθ.1
  let κ : Nat → Term Symbol := fun _ => .symbol b
  have hsteps : ∀ k i, (j :: js)[k]? = some i → ValueStep E (GroundWithin d) i
      (((leftArg (flowsOn b E) (wordMatching j js false) k).subst θ).subst κ)
      (((rightArg (flowsOn b E) (wordMatching j js false) k).subst θ).subst κ) := by
    intro k i hk
    have hi : (wordMatching j js false).instances[k]? = some i := by
      rw [wordMatching_getElem?, hk]
    have hkl : k ≤ js.length := by
      have h := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.length_cons] at h
      omega
    obtain ⟨h₁, h₂⟩ := hv k hkl
    refine ⟨⟨fun y => Unifiers.absent_subst_symbol b y _, ?_⟩,
      ⟨fun y => Unifiers.absent_subst_symbol b y _, ?_⟩, fun y => (θ (slot k y)).subst κ, ?_, ?_⟩
    · rw [Unifiers.height_subst_symbol]
      exact h₁
    · rw [Unifiers.height_subst_symbol]
      exact h₂
    · rw [leftArg_eq hi, Term.subst_rename, Term.subst_comp]
      rfl
    · rw [rightArg_eq hi, Term.subst_rename, Term.subst_comp]
      rfl
  have hlinks : ∀ k < js.length,
      ((rightArg (flowsOn b E) (wordMatching j js false) k).subst θ).subst κ =
        ((leftArg (flowsOn b E) (wordMatching j js false) (k + 1)).subst θ).subst κ :=
    fun k hk => congrArg (fun t => t.subst κ)
      (hs _ ((read_equations _ _ id 0 js.length _).mpr ⟨k, by omega, by omega, rfl⟩))
  exact ⟨_, _, valuePairs_of_values E (GroundWithin d) j js _ _ hsteps hlinks⟩

/-- **Lemma A.34 "Heights along words"** (RES-303, Paper IV Appendix A.6): a one-symbol
programme satisfies `H_d` on `R` exactly when every route of indices with a position on `R` has
a flow and the arguments of its flows have height at most `d`, and, for any two such words with
flows `[a₁, b₁]` and `[a₂, b₂]`, every principal unifier `σ` of `b₁` and `a₂`, renamed apart,
gives `b₁` a height at most `d`. -/
theorem OneSymbol.satisfiesHeight_iff_heights_along_words (hP : OneSymbol P R b E negAt posAt)
    {d : Nat} :
    SatisfiesHeight P R d ↔
      (∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
        (∃ u u', FlowOf (pathOfWord E j js) u u') ∧
          ∀ u u', FlowOf (pathOfWord E j js) u u' → height u ≤ d ∧ height u' ≤ d) ∧
      (∀ j js j₂ js₂, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') →
        HasPosition P R j₂ → (∀ j' ∈ js₂, HasPosition P R j') →
        ∀ (a₁ b₁ a₂ b₂ : Term Symbol) (σ : Nat → Term Symbol),
        FlowOf (pathOfWord E j js) a₁ b₁ → FlowOf (pathOfWord E j₂ js₂) a₂ b₂ →
        Principal [(b₁.rename (slot 0), a₂.rename (slot 1))] σ →
          height ((b₁.rename (slot 0)).subst σ) ≤ d) := by
  constructor
  · intro hd
    have hvals := hP.satisfiesHeight_iff_routeValues.mp hd
    refine ⟨fun j js hj hjs hr => ⟨?_, fun u u' hf => hP.route_flows_height_le hd hj hjs hr hf⟩,
      fun j js j₂ js₂ hj hjs hj₂ hjs₂ a₁ b₁ a₂ b₂ σ hf₁ hf₂ hσ => ?_⟩
    · obtain ⟨g, g', hg⟩ := hvals j js hj hjs hr
      exact exists_flowOf_of_realizes (realizes_of_valuePairs j js hg)
    · have he : (b₁.rename (slot 0)).subst σ = (a₂.rename (slot 1)).subst σ :=
        hσ.1 _ (List.mem_singleton_self _)
      have hpos : ∀ i ∈ js ++ j₂ :: js₂, HasPosition P R i := fun i hi => by
        rcases List.mem_append.mp hi with hi | hi
        · exact hjs i hi
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact hj₂
          · exact hjs₂ i hi
      obtain ⟨g, g'', hg⟩ := hvals j _ hj hpos (isRoute_append_of_closes hf₁ hf₂ ⟨σ, he⟩)
      obtain ⟨v, hv₁, hv₂⟩ := valuePairs_append (j :: js) (j₂ :: js₂) hg
      obtain ⟨τ, hτ⟩ := instance_link_of_realizes hf₁ hf₂ (realizes_of_valuePairs j js hv₁)
        (realizes_of_valuePairs j₂ js₂ hv₂)
      rw [Term.subst_pair] at hτ
      obtain ⟨hτb, hτa⟩ := Term.pair.inj hτ
      obtain ⟨θ, hθ⟩ := hσ.2 τ fun e he' => by
        rw [List.mem_singleton.mp he']
        exact hτb.trans hτa.symm
      have h := height_le_subst θ ((b₁.rename (slot 0)).subst σ)
      rw [← FactorsThrough.subst_eq hθ, hτb] at h
      exact h.trans (valuePairs_last j js hv₁).2
  · rintro ⟨hw, hl⟩
    refine hP.satisfiesHeight_of_heights_along_words hw
      fun j js j₂ js₂ hj hjs hj₂ hjs₂ a₁ b₁ a₂ b₂ hf₁ hf₂ hc => ?_
    obtain ⟨τ, hτ⟩ := hc
    have hsol : Solves [(b₁.rename (slot 0), a₂.rename (slot 1))] τ := fun e he => by
      rw [List.mem_singleton.mp he]
      exact hτ
    obtain ⟨σ, hσ⟩ := ResourceClosure.principal_exists ⟨τ, hsol⟩
    exact ⟨σ, hσ, hl j js j₂ js₂ hj hjs hj₂ hjs₂ a₁ b₁ a₂ b₂ σ hf₁ hf₂ hσ⟩

end OneSymbol

end Matchings
end Contraction
