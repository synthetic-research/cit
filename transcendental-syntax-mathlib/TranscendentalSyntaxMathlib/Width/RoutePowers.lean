import TranscendentalSyntax.Width.Chains.PathClosure
import TranscendentalSyntaxMathlib.Width.GradedFiniteness
import TranscendentalSyntaxMathlib.Width.RouteFlows
import TranscendentalSyntaxMathlib.Unification.UnifierHeight

/-!
# The powers of a closed route

Proposition "Route flows"(2) (RES-130), being placed in Paper IV (Resources) Section 7.9 ("Two
positions per index"): let `P` satisfy (H) on `R`, and let `ρ` be a closed route; then the flows
of the routes `ρ^n := ρ ⋯ ρ`, of `n ≥ 1` copies of `ρ`, are finitely many, up to renaming.

The placed proof gives every copy of `ρ` the values of a ground unifier of the matching of `ρ`,
as in the proof of Proposition "Repeating one context", and so bounds the heights of the flow of
`ρ^n`. Read on relations, as `Width/ClosingRotation.lean` reads closing, the argument needs no
unifier of the matching: the matching of `ρ` is solvable exactly when the flow of `ρ` is defined
and closes, that is, when the path of `ρ` realizes some pair `(z, z)` (`flowCloses_iff`); then
the path of `ρ^n` realizes `(z, z)` for every `n` (`realizes_powerTail`), so every flow of `ρ^n`
has `(z, z)` as an instance.

* **The flows of the paths that realize one pair are finitely many**
  (`flows_realizing_cover`): a flow of a path that realizes `(x, y)` has `(x, y)` as an
  instance, so it has at most the nodes of `(x, y)` and its symbols occur in `x` or `y`; the
  core's `finite_variants` gives one finite list that covers them all, up to renaming. Its
  arguments are no higher than `x` and `y` (`height_le_of_flowOf`).
* **Proposition "Route flows"(2), on flows** (`powers_cover`): when the flow of a word `ρ` is
  defined and closes, one finite list covers the flows of all its powers. Nothing else is
  assumed: not (H), and not that `ρ` is a route. The powers of a closed route are closed routes
  (`isClosedRoute_powerTail`).
* **With a height** (`powers_height_le`): taking for `z` the common value of the two arguments of
  the flow `[u, u']` of `ρ` under a principal unifier of `u ≐ u'`, the flows of all the powers
  have arguments of height at most the number of pairs of `u` and `u'`
  (`Width/UnifierHeight.lean`).
* **On programmes** (`OneSymbol.route_powers_cover`, `OneSymbol.route_powers_height_le`): for a
  one-symbol programme that satisfies (H) on `R` (`Width/RouteFlows.lean`), the matching of a
  closed route is solvable, so its flow is defined and closes (`OneSymbol.satisfiesH_iff_routes`),
  and the above applies. The programmes of the placed statement, with at most two positions on
  `R` per index and any symbols and signs, are not formalised here: their routes are walks of
  steps, whose matchings are not those of the core's two-literal programmes.

Uses, from the core: `ResourcePath.Path` with `realizes`, `height_le_subst`;
`GroundBasis.Instance`, `Variant`, `symbols`; `ResourceAlphabet.Over`, `enumerate`,
`finite_variants`; `ResourceOverlay.nodes`, `nodes_le_subst`; `ResourceClosure.principal_exists`;
`FiniteUnification.Principal`. From this package: `Width/DisjointFlows.lean`
(`realizes_appendPath`), `Width/SharedValues.lean` (`FlowOf`), `Width/ClosingRotation.lean`
(`Closes`, `FlowCloses`, `flowCloses_iff`), `Width/ProgrammeWords.lean` (`pathOfWord`,
`pathOfWord_append`, `Partners`, `IsRoute`, `IsClosedRoute`), `Width/GradedFiniteness.lean`
(`over_of_subst`), `Width/UnifierHeight.lean` (`pairNodes`, `height_closing_le`) and
`Width/RouteFlows.lean` (`OneSymbol`, `HasPosition`, `OneSymbol.satisfiesH_iff_routes`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceOverlay ProtectedFork FiniteUnification
  ResourceAlphabet GroundBasis

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## The flows of the paths that realize one pair -/

/-- A flow of a path that realizes `(x, y)` has `(x, y)` as an instance. -/
theorem instance_of_flowOf {p : Path Symbol} {a b x y : Term Symbol} (h : FlowOf p a b)
    (hr : p.realizes x y) : Instance (.pair x y) (.pair a b) :=
  (h x y).mpr hr

/-- The arguments of a flow of a path that realizes `(x, y)` are no higher than `x` and `y`. -/
theorem height_le_of_flowOf {p : Path Symbol} {a b x y : Term Symbol} (h : FlowOf p a b)
    (hr : p.realizes x y) : height a ≤ height x ∧ height b ≤ height y := by
  obtain ⟨ρ, hρ⟩ := instance_of_flowOf h hr
  rw [Term.subst_pair] at hρ
  obtain ⟨h₁, h₂⟩ := Term.pair.inj hρ
  exact ⟨h₁ ▸ height_le_subst ρ a, h₂ ▸ height_le_subst ρ b⟩

/-- **The flows of the paths that realize one pair are finitely many, up to renaming**: one
finite list covers the flows of all the paths that realize `(x, y)`, whatever their length. -/
theorem flows_realizing_cover (x y : Term Symbol) :
    ∃ M : List (Term Symbol), ∀ (p : Path Symbol) (a b : Term Symbol), FlowOf p a b →
      p.realizes x y → ∃ G ∈ M, Variant (.pair a b) G := by
  refine ⟨enumerate (symbols (.pair x y)) (nodes (.pair x y)) (nodes (.pair x y)),
    fun p a b h hr => ?_⟩
  obtain ⟨ρ, hρ⟩ := instance_of_flowOf h hr
  apply finite_variants
  · exact over_of_subst (σ := ρ) (by rw [hρ]; exact fun s hs => hs)
  · rw [← hρ]
    exact nodes_le_subst ρ _

/-! ## The powers of a word -/

/-- The letters after the first of `n + 1` copies of the word `j :: js`: the word `ρ^(n+1)` is
`j :: powerTail j js n`. -/
def powerTail (j : ι) (js : List ι) : Nat → List ι
  | 0 => js
  | n + 1 => js ++ j :: powerTail j js n

/-- **The path of every power of a word realizes the pairs `(z, z)` of the word.** -/
theorem realizes_powerTail (E : ι → Term Symbol × Term Symbol) (j : ι) (js : List ι)
    {z : Term Symbol} (h : (pathOfWord E j js).realizes z z) :
    ∀ n, (pathOfWord E j (powerTail j js n)).realizes z z
  | 0 => h
  | n + 1 => by
    show (pathOfWord E j (js ++ j :: powerTail j js n)).realizes z z
    rw [pathOfWord_append, realizes_appendPath]
    exact ⟨z, h, realizes_powerTail E j js h n⟩

/-- A route followed by a route is a route exactly when the last letter of the first is followed
by a partner. -/
theorem isRoute_append (E : ι → Term Symbol × Term Symbol) :
    ∀ (j : ι) (js : List ι) (j' : ι) (js' : List ι),
      IsRoute E j (js ++ j' :: js') ↔
        IsRoute E j js ∧ Partners E ((j :: js).getLast (List.cons_ne_nil j js)) j' ∧
          IsRoute E j' js'
  | j, [], j', js' => by
    show Partners E j j' ∧ IsRoute E j' js' ↔ True ∧ Partners E j j' ∧ IsRoute E j' js'
    rw [true_and]
  | j, k :: ks, j', js' => by
    show Partners E j k ∧ IsRoute E k (ks ++ j' :: js') ↔
      (Partners E j k ∧ IsRoute E k ks) ∧
        Partners E ((j :: k :: ks).getLast (List.cons_ne_nil j (k :: ks))) j' ∧ IsRoute E j' js'
    rw [isRoute_append E k ks j' js', List.getLast_cons (List.cons_ne_nil k ks)]
    exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, h₂⟩, h₃, h₄⟩, fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

theorem getLast_powerTail (j : ι) (js : List ι) :
    ∀ n, (j :: powerTail j js n).getLast (List.cons_ne_nil _ _) =
      (j :: js).getLast (List.cons_ne_nil j js)
  | 0 => rfl
  | n + 1 => by
    have h : (j :: (js ++ j :: powerTail j js n)).getLast (List.cons_ne_nil _ _) =
        (j :: powerTail j js n).getLast (List.cons_ne_nil _ _) := by
      simp
    exact h.trans (getLast_powerTail j js n)

/-- **The powers of a closed route are closed routes.** -/
theorem isClosedRoute_powerTail {E : ι → Term Symbol × Term Symbol} {j : ι} {js : List ι}
    (h : IsClosedRoute E j js) : ∀ n, IsClosedRoute E j (powerTail j js n)
  | 0 => h
  | n + 1 => by
    have ih := isClosedRoute_powerTail h n
    refine ⟨(isRoute_append E j js j (powerTail j js n)).mpr ⟨h.1, h.2, ih.1⟩, ?_⟩
    have hl := getLast_powerTail j js (n + 1)
    rw [hl]
    exact h.2

/-! ## Proposition "Route flows"(2) -/

/-- **Proposition "Route flows"(2), on flows** (RES-130, being placed in Paper IV (Resources)
Section 7.9, "Two positions per index"): when the flow of a word `ρ` is defined and closes, the
flows of its powers `ρ^n`, `n ≥ 1`, are finitely many, up to renaming. -/
theorem powers_cover (E : ι → Term Symbol × Term Symbol) (j : ι) (js : List ι)
    (h : FlowCloses (pathOfWord E j js)) :
    ∃ M : List (Term Symbol), ∀ n (a b : Term Symbol),
      FlowOf (pathOfWord E j (powerTail j js n)) a b → ∃ G ∈ M, Variant (.pair a b) G := by
  obtain ⟨z, hz⟩ := (flowCloses_iff _).mp h
  obtain ⟨M, hM⟩ := flows_realizing_cover z z
  exact ⟨M, fun n a b hf => hM _ a b hf (realizes_powerTail E j js hz n)⟩

/-- **The closing of a flow has a most general value.** When `[u, u']` closes, a principal unifier
`μ` of `u ≐ u'` gives the common value `u[μ]`, of height at most the number of pairs of `u` and
`u'`, of which every common value of `u` and `u'` is an instance. -/
theorem exists_closing_value {u u' : Term Symbol} (hc : Closes u u') :
    ∃ v : Term Symbol, Instance (.pair v v) (.pair u u') ∧
      height v ≤ (Unifiers.pairNodes u).length + (Unifiers.pairNodes u').length ∧
      ∀ z, Instance (.pair z z) (.pair u u') → Instance z v := by
  obtain ⟨σ, hσ⟩ := hc
  obtain ⟨μ, hμ⟩ := ResourceClosure.principal_exists (eqs := [(u, u')])
    ⟨σ, fun e he => by rw [List.mem_singleton.mp he]; exact hσ⟩
  have hμe : u.subst μ = u'.subst μ := hμ.1 _ (List.mem_singleton_self _)
  refine ⟨u.subst μ, ⟨μ, by rw [Term.subst_pair, ← hμe]⟩, Unifiers.height_closing_le hμ, ?_⟩
  rintro z ⟨τ, hτ⟩
  rw [Term.subst_pair] at hτ
  obtain ⟨h₁, h₂⟩ := Term.pair.inj hτ
  obtain ⟨θ, hθ⟩ := hμ.2 τ fun e he => by
    rw [List.mem_singleton.mp he]
    exact h₁.trans h₂.symm
  exact ⟨θ, by rw [← h₁, FactorsThrough.subst_eq hθ u]⟩

/-- **Proposition "Route flows"(2), with a height** (RES-130, being placed in Paper IV Section
7.9): when the flow `[u, u']` of a word `ρ` closes, the flows of all its powers have arguments of
height at most the number of pairs of `u` and `u'`, the height of the common value of `u` and
`u'` under a principal unifier. -/
theorem powers_height_le (E : ι → Term Symbol × Term Symbol) (j : ι) (js : List ι)
    {u u' : Term Symbol} (hf : FlowOf (pathOfWord E j js) u u') (hc : Closes u u') :
    ∀ n (a b : Term Symbol), FlowOf (pathOfWord E j (powerTail j js n)) a b →
      height a ≤ (Unifiers.pairNodes u).length + (Unifiers.pairNodes u').length ∧
        height b ≤ (Unifiers.pairNodes u).length + (Unifiers.pairNodes u').length := by
  obtain ⟨v, hv, hK, -⟩ := exists_closing_value hc
  have hz : (pathOfWord E j js).realizes v v := (hf v v).mp hv
  intro n a b hab
  obtain ⟨h₁, h₂⟩ := height_le_of_flowOf hab (realizes_powerTail E j js hz n)
  exact ⟨h₁.trans hK, h₂.trans hK⟩

end GradedFlows

namespace Matchings

open TranscendentalSyntax ProtectedFork GroundBasis GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}
variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **Proposition "Route flows"(2)** (RES-130, being placed in Paper IV (Resources) Section 7.9,
"Two positions per index"), for one-symbol programmes: let `P` satisfy (H) on `R`, and let `ρ` be
a closed route; then the flows of the routes `ρ^n`, `n ≥ 1`, are finitely many, up to renaming.
(H) is used only through the matching of `ρ`, which it makes solvable. -/
theorem OneSymbol.route_powers_cover (hP : OneSymbol P R b E negAt posAt) (hH : SatisfiesH P R)
    {j : ι} {js : List ι} (hj : HasPosition P R j) (hjs : ∀ j' ∈ js, HasPosition P R j')
    (hr : IsClosedRoute E j js) :
    ∃ M : List (Term Symbol), ∀ n (a b : Term Symbol),
      FlowOf (pathOfWord E j (powerTail j js n)) a b → ∃ G ∈ M, Variant (.pair a b) G :=
  powers_cover E j js ((hP.satisfiesH_iff_routes.mp hH).2 j js hj hjs hr)

/-- **Proposition "Route flows"(2), with a height**, for one-symbol programmes: under (H), the
flow `[u, u']` of a closed route `ρ` closes, and the flows of all the routes `ρ^n` have arguments
of height at most the number of pairs of `u` and `u'`. -/
theorem OneSymbol.route_powers_height_le (hP : OneSymbol P R b E negAt posAt)
    (hH : SatisfiesH P R) {j : ι} {js : List ι} (hj : HasPosition P R j)
    (hjs : ∀ j' ∈ js, HasPosition P R j') (hr : IsClosedRoute E j js) {u u' : Term Symbol}
    (hf : FlowOf (pathOfWord E j js) u u') :
    ∀ n (a b : Term Symbol), FlowOf (pathOfWord E j (powerTail j js n)) a b →
      height a ≤ (Unifiers.pairNodes u).length + (Unifiers.pairNodes u').length ∧
        height b ≤ (Unifiers.pairNodes u).length + (Unifiers.pairNodes u').length := by
  obtain ⟨u₀, u₀', hf₀, hc₀⟩ := (hP.satisfiesH_iff_routes.mp hH).2 j js hj hjs hr
  exact powers_height_le E j js hf (closes_of_variant (variant_of_flowOf hf₀ hf) hc₀)

end Matchings
end Contraction
