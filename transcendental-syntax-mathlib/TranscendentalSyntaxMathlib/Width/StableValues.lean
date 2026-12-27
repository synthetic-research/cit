import TranscendentalSyntaxMathlib.Width.MonadicGains
import TranscendentalSyntaxMathlib.Width.StableScheme

/-!
# Values in the scheme of row 8

The values of the local vertices of the scheme of row 8 of Theorem 7.12 (RES-082) of Paper IV
(Resources), Appendix A.6, "Rows 7 and 8: marked contexts", and the step "under (H), each `Γ°` of
Lemma 7.10 is solvable, and its chosen edges form closed walks, which have gain `0`; so its gain
is `0`".

* **Values** (`stackValue`, `stackValue_keyOf`): under a substitution `W` of an instance, the
  vertex `(ξ, ω)` has the value of `ξ` under `W` at the stack `ω`, `ξ[W]|_ω`, when it exists.
* **Steps keep or lower values** (`HeightStep`, `placeLocal_heightStep`, `placeLink_heightStep`): an
  edge of gain `0`, a child edge or a link edge on a solved link, joins two vertices whose values
  both exist or both do not, and are equal; a strict edge, of gain `1`, goes from a pair to its
  child, both values existing, the second lower than the first.
* **Closings have gain `0` under (H)** (`gainOf_closingEdges_stable`): (H) gives a solution of
  the closing of a repeat, which solves each of its links (`closing_solvesLink`). Each chosen edge
  of the closing gains at most the potential `-hgt` of the value at its end minus that at its
  start (`heightPot`, `HeightStep.le_heightPot`), and the chosen edges are balanced
  (`closing_balanced`), so their gain is at most `0` (`gainOf_le_zero_of_balanced`); every gain is
  `0` or `1`, so it is `0`. A vertex whose value does not exist has the potential `0`: the edges
  at it have gain `0`, and the other ends of these edges have no value either. The paper splits
  the chosen edges into closed walks instead, of which those with a strict edge have values at
  every vertex.

Uses, from the core: `Clause`, `FiniteUnification.Solves`, `Interaction.equations`, `Literal`,
`Literal.arg`, `ProtectedFork.height`; `Term` with `pair`, `subst` and `subst_pair`. From this
package: `Width/AddressAutomaton.lean` (`subtermAt_pair_append`), `Width/AddressTrees.lean`
(`AddressTree` with `down`, `label`, `Partners`, `up` and `WellFormed`), `Width/CycleRankOne.lean`
(`argAt_of_literalAt`), `Width/MarkedChains.lean` (`gainOf_le_zero_of_balanced`),
`Width/MarkedClosings.lean` (`AddressTree.closing_balanced`, `AddressTree.closingAddresses`,
`AddressTree.closingEdges`, `AddressTree.closingParent` and `AddressTree.mem_closingAddresses`),
`Width/MarkedPaths.lean` (`pick_ends`), `Width/MarkedTrees.lean` (`AddressTree.IsRepeat`,
`AddressTree.IsRepeat.key`, `AddressTree.localsAt`, `AddressTree.MarkingValid`,
`AddressTree.recordAt`, `chosenEdges`, `countAt`, `gainOf`, `Marking`, `MarkingScheme.linkEdges`,
`MarkingScheme.localEdges`, `MarkingScheme.vertices`, `placeLink`, `placeLocal`, `placeSide`;
`SchemeEdge` with `dst`, `pick` and `src`), `Width/Matchings.lean` (`SatisfiesH`),
`Width/MonadicGains.lean` (`AddressTree.closing_solvesLink`, `AddressTree.closingParent_mem` and
`AddressTree.closingValue`), `Width/Rounds.lean` (`Address`, `subtermAt` and
`subtermAt_cons_eq_some`), `Width/RouteFlows.lean` (`argAt`, `literalAt` and `PositionOn`),
`Width/StableScheme.lean` (`childEdge`, `keyOf`, `linkEdge`, `linkEdges_ends`, `localEdges_ends`,
`mem_linkEdges`, `mem_localEdges`, `mem_pairAddresses`, `stableScheme`, `StackVertex` and
`strictEdge`) and `Width/TreeParts.lean` (`AddressTree.closing` and
`AddressTree.isMatching_closing`). From Mathlib: `le_antisymm` and `le_refl`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v w
variable {ι : Type u} {Symbol : Type v}

/-! ## Values -/

section Values

variable (P : ι → Clause Symbol)

/-- **The value of a local vertex of row 8** of the index `j`, under the substitution `W` of
its instance: the subterm, at its stack, of the value of its node, when it exists. -/
def stackValue (j : ι) (W : Nat → Term Symbol) (v : StackVertex) : Option (Term Symbol) :=
  match v.1 with
  | .inl q => (subtermAt (argAt P j q.1) q.2).bind fun s => subtermAt (s.subst W) v.2
  | .inr y => subtermAt (W y) v.2

variable {P}

/-- The value of the node at `α` of the argument at `p`, at the stack `ω`: the subterm at `ω` of
the value of the subterm at `α`. -/
theorem stackValue_keyOf (j : ι) (W : Nat → Term Symbol) (p : Nat) (α : Address)
    (ω : List Bool) : stackValue P j W (keyOf (argAt P j p) p α, ω) =
      (subtermAt (argAt P j p) α).bind fun s => subtermAt (s.subst W) ω := by
  unfold keyOf
  split
  · next y h => rw [h]; rfl
  · rfl

/-- **A child edge keeps values**: the child at `ω` and the pair at `ω ++ [b]` have one value, or
none. -/
theorem childEdge_values {j : ι} {p : Nat} {α : Address} {l r : Term Symbol}
    (hlr : subtermAt (argAt P j p) α = some (.pair l r)) (W : Nat → Term Symbol) (b : Bool)
    (ω : List Bool) :
    stackValue P j W (childEdge (argAt P j p) p α b ω).src =
      stackValue P j W (childEdge (argAt P j p) p α b ω).dst := by
  show stackValue P j W (keyOf (argAt P j p) p (b :: α), ω) = stackValue P j W (.inl (p, α), _)
  rw [stackValue_keyOf, subtermAt_cons_eq_some.mpr ⟨l, r, hlr, rfl⟩]
  show _ = (subtermAt (argAt P j p) α).bind fun s => subtermAt (s.subst W) (ω ++ [b])
  rw [hlr, Option.bind_some, Option.bind_some, Term.subst_pair, subtermAt_pair_append]
  cases b <;> rfl

/-- **A strict edge lowers values**: from a pair to its child, both values existing, the value of
the child lower than that of the pair. -/
theorem strictEdge_values {j : ι} {p : Nat} {α : Address} {l r : Term Symbol}
    (hlr : subtermAt (argAt P j p) α = some (.pair l r)) (W : Nat → Term Symbol) (b : Bool) :
    ∃ s s', stackValue P j W (strictEdge (argAt P j p) p α b).src = some s ∧
      stackValue P j W (strictEdge (argAt P j p) p α b).dst = some s' ∧ height s' < height s := by
  refine ⟨(Term.pair l r).subst W, (if b then r else l).subst W, ?_, ?_, ?_⟩
  · show (subtermAt (argAt P j p) α).bind (fun s => subtermAt (s.subst W) []) = _
    rw [hlr]
    rfl
  · show stackValue P j W (keyOf (argAt P j p) p (b :: α), []) = _
    rw [stackValue_keyOf, subtermAt_cons_eq_some.mpr ⟨l, r, hlr, rfl⟩]
    rfl
  · rw [Term.subst_pair]
    show height ((if b then r else l).subst W) < 1 + max (height (l.subst W)) (height (r.subst W))
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **A link edge on a solved link keeps values**: the roots of the two arguments at one stack
have one value, or none, when the substitutions of the two instances unify the arguments. -/
theorem linkEdge_values {j j' : ι} {p p' : Nat} {b b' : Literal Symbol}
    (hb : literalAt P j p = some b) (hb' : literalAt P j' p' = some b')
    {W W' : Nat → Term Symbol} (hW : b.arg.subst W = b'.arg.subst W') (ω : List Bool) :
    stackValue P j W (linkEdge (argAt P j p) p (argAt P j' p') p' ω).src.2 =
      stackValue P j' W' (linkEdge (argAt P j p) p (argAt P j' p') p' ω).dst.2 := by
  show stackValue P j W (keyOf (argAt P j p) p [], ω) =
    stackValue P j' W' (keyOf (argAt P j' p') p' [], ω)
  rw [stackValue_keyOf, stackValue_keyOf]
  show subtermAt ((argAt P j p).subst W) ω = subtermAt ((argAt P j' p').subst W') ω
  rw [argAt_of_literalAt hb, argAt_of_literalAt hb', hW]

end Values

/-! ## Steps -/

section Steps

variable {X : Type w}

/-- **A step that keeps or lowers values**: of gain `0` between two vertices with one value or
none, or of gain `1` from a vertex with a value to one with a lower value. -/
def HeightStep (val : X → Option (Term Symbol)) (E : X × X × Int) : Prop :=
  (E.2.2 = 0 ∧ val E.1 = val E.2.1) ∨
    (E.2.2 = 1 ∧ ∃ s s', val E.1 = some s ∧ val E.2.1 = some s' ∧ height s' < height s)

/-- **The potential of heights**: minus the height of the value, and `0` without a value. -/
def heightPot (val : X → Option (Term Symbol)) (x : X) : Int :=
  match val x with
  | some s => -(height s : Int)
  | none => 0

/-- **A step gains at most the potential of heights at its end minus that at its start.** -/
theorem HeightStep.le_heightPot {val : X → Option (Term Symbol)} {E : X × X × Int}
    (h : HeightStep val E) : E.2.2 ≤ heightPot val E.2.1 - heightPot val E.1 := by
  rcases h with ⟨h0, hv⟩ | ⟨h1, s, s', hs, hs', hlt⟩
  · rw [h0, heightPot, heightPot, hv]
    omega
  · simp only [heightPot, hs, hs', h1]
    omega

/-- A step gains `0` or `1`. -/
theorem HeightStep.nonneg {val : X → Option (Term Symbol)} {E : X × X × Int}
    (h : HeightStep val E) : 0 ≤ E.2.2 := by
  rcases h with ⟨h0, -⟩ | ⟨h1, -⟩ <;> omega

/-- Steps of nonnegative gains have a nonnegative gain. -/
theorem gainOf_nonneg : ∀ {l : List (X × X × Int)}, (∀ E ∈ l, 0 ≤ E.2.2) → 0 ≤ gainOf l
  | [], _ => le_refl _
  | E :: l, h => by
    have ih := gainOf_nonneg fun E' hE' => h E' (List.mem_cons_of_mem E hE')
    have hE := h E List.mem_cons_self
    simp only [gainOf, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- **Balanced steps have gain `0`**: steps that keep or lower values, and as many of which
enter each end of one of them as leave it. -/
theorem gainOf_eq_zero_of_heightSteps [DecidableEq X] {val : X → Option (Term Symbol)}
    {l : List (X × X × Int)} (h : ∀ E ∈ l, HeightStep val E)
    (hb : ∀ E ∈ l, ∀ v, v = E.1 ∨ v = E.2.1 → countAt true l v = countAt false l v) :
    gainOf l = 0 :=
  le_antisymm (gainOf_le_zero_of_balanced (heightPot val) (fun E hE => (h E hE).le_heightPot) hb)
    (gainOf_nonneg fun E hE => (h E hE).nonneg)

end Steps

/-! ## Placed steps -/

namespace AddressTree

section Placed

variable {P : ι → Clause Symbol} {R : Symbol → Prop} [DecidablePred R] {k : Nat}
  {α : Type w} [DecidableEq α] {T : AddressTree ι α}

/-- **The values of the local vertices of a tree** under a family `F`: at each address, its
substitution. -/
def treeValue (P : ι → Clause Symbol) (T : AddressTree ι α) (F : List α → Nat → Term Symbol)
    (u : List α × StackVertex) : Option (Term Symbol) :=
  stackValue P (T.label u.1) (F u.1) u.2

omit [DecidableEq α] in
/-- **A local edge placed at an address keeps or lowers values.** -/
theorem placeLocal_heightStep (F : List α → Nat → Term Symbol) {a : List α}
    {e : SchemeEdge StackVertex} (he : e ∈ (stableScheme P R k).localEdges (T.label a))
    {d : Option Bool} {E : StackVertex × StackVertex × Int} (hE : e.pick d = some E) :
    HeightStep (treeValue P T F) (placeLocal a E) := by
  obtain ⟨p, β, b, -, hβ, rfl | ⟨ω, -, rfl⟩⟩ := mem_localEdges.mp he
  · obtain ⟨l, r, hlr⟩ := mem_pairAddresses.mp hβ
    obtain ⟨s, s', hs, hs', hlt⟩ := strictEdge_values hlr (F a) b
    match d, hE with
    | some true, hE =>
      simp only [SchemeEdge.pick, strictEdge, Option.map_some, Option.some.injEq] at hE
      subst hE
      exact Or.inr ⟨rfl, s, s', hs, hs', hlt⟩
    | some false, hE => simp [SchemeEdge.pick, strictEdge] at hE
    | none, hE => simp [SchemeEdge.pick] at hE
  · obtain ⟨l, r, hlr⟩ := mem_pairAddresses.mp hβ
    have hv := childEdge_values hlr (F a) b ω
    match d, hE with
    | some true, hE =>
      simp only [SchemeEdge.pick, childEdge, Option.map_some, Option.some.injEq] at hE
      subst hE
      exact Or.inl ⟨rfl, hv⟩
    | some false, hE =>
      simp only [SchemeEdge.pick, childEdge, Option.map_some, Option.some.injEq] at hE
      subst hE
      exact Or.inl ⟨rfl, hv.symm⟩
    | none, hE => simp [SchemeEdge.pick] at hE

omit [DecidableEq α] in
/-- **A link edge placed on a solved link keeps values**: on a link from `par`, of the index `j`
of the position `p`, to `a`, of the index `j'` of the position `p'`, whose literals the
substitutions of `par` and `a` unify. -/
theorem placeLink_heightStep (F : List α → Nat → Term Symbol) {par a : List α} {j j' : ι}
    {p p' : Nat} (hl : T.label par = j) (hl' : T.label a = j') {b b' : Literal Symbol}
    (hb : literalAt P j p = some b) (hb' : literalAt P j' p' = some b')
    (hW : b.arg.subst (F par) = b'.arg.subst (F a)) {e : SchemeEdge (Bool × StackVertex)}
    (he : e ∈ (stableScheme P R k).linkEdges j p j' p') {d : Option Bool}
    {E : (Bool × StackVertex) × (Bool × StackVertex) × Int} (hE : e.pick d = some E) :
    HeightStep (treeValue P T F) (placeLink par a E) := by
  obtain ⟨ω, -, rfl⟩ := mem_linkEdges.mp he
  have hv := linkEdge_values hb hb' hW ω
  match d, hE with
  | some true, hE =>
    simp only [SchemeEdge.pick, linkEdge, Option.map_some, Option.some.injEq] at hE
    subst hE
    refine Or.inl ⟨rfl, ?_⟩
    simp only [placeLink, placeSide, treeValue, Bool.false_eq_true, ↓reduceIte, hl, hl']
    exact hv
  | some false, hE =>
    simp only [SchemeEdge.pick, linkEdge, Option.map_some, Option.some.injEq] at hE
    subst hE
    refine Or.inl ⟨rfl, ?_⟩
    simp only [placeLink, placeSide, treeValue, Bool.false_eq_true, ↓reduceIte, hl, hl']
    exact hv.symm
  | none, hE => simp [SchemeEdge.pick] at hE

/-! ## Closings -/

variable {m : Marking α} {g c₀ : List α} {x' : α}

/-- **The chosen edges of a closing keep or lower values**, under the family of the context given
by a solution of the closing, and their ends are local vertices of addresses of the closing. -/
theorem closingEdges_spec (hT : T.WellFormed) (hp : T.Partners P R)
    (h : T.IsRepeat (stableScheme P R k) m g c₀ x') {θ : Nat → Term Symbol}
    (hθ : Solves ((T.closing g c₀ x').equations P) θ) :
    ∀ E ∈ T.closingEdges (stableScheme P R k) m g c₀ x',
      HeightStep (treeValue P T (T.closingValue g c₀ x' θ)) E ∧
      (E.1.1 ∈ T.closingAddresses g c₀ x' ∧
        E.1.2 ∈ (stableScheme P R k).vertices (T.label E.1.1)) ∧
      (E.2.1.1 ∈ T.closingAddresses g c₀ x' ∧
        E.2.1.2 ∈ (stableScheme P R k).vertices (T.label E.2.1.1)) := by
  intro E hE
  unfold closingEdges at hE
  rcases List.mem_append.mp hE with hE | hE
  · obtain ⟨a, ha, hE⟩ := List.mem_flatMap.mp hE
    obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hE
    unfold localsAt chosenEdges at hE'
    obtain ⟨⟨e, d⟩, hed, hpick⟩ := List.mem_filterMap.mp hE'
    have he := (List.of_mem_zip hed).1
    have hpick' : e.pick d = some E' := hpick
    obtain ⟨h₁, h₂⟩ := pick_ends hpick'
    obtain ⟨hsrc, hdst⟩ := localEdges_ends he
    refine ⟨placeLocal_heightStep _ he hpick', ⟨ha, ?_⟩, ⟨ha, ?_⟩⟩
    · show E'.1 ∈ _
      rcases h₁ with h₁ | h₁ <;> rw [h₁] <;> assumption
    · show E'.2.1 ∈ _
      rcases h₂ with h₂ | h₂ <;> rw [h₂] <;> assumption
  · obtain ⟨a, ha, hE⟩ := List.mem_flatMap.mp hE
    obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hE
    unfold recordAt chosenEdges at hE'
    obtain ⟨⟨e, d⟩, hed, hpick⟩ := List.mem_filterMap.mp hE'
    have he := (List.of_mem_zip hed).1
    have hpick' : e.pick d = some E' := hpick
    obtain ⟨haT, hga, -⟩ := mem_closingAddresses.mp ha
    have ha₀ : a ≠ [] := fun h0 => h.2.1 (List.suffix_nil.mp (h0 ▸ hga))
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha₀
    obtain ⟨b, b', hb, hb', hR, hc⟩ := hp haT
    have hW := closing_solvesLink hT h hθ ha hb hb'
    obtain ⟨hpar, hlab⟩ := closingParent_mem hT h ha
    have hpos : PositionOn P R (T.label t) (T.down (x :: t)) := ⟨b, hb, hR⟩
    have hpos' : PositionOn P R (T.label (x :: t)) (T.up (x :: t)) := ⟨b', hb', hc.2.1 ▸ hR⟩
    obtain ⟨hs₁, hd₁, hsv, hdv⟩ := linkEdges_ends hpos hpos' he
    have hend : ∀ u, u = e.src ∨ u = e.dst →
        (placeSide (closingParent g c₀ (x :: t)) (x :: t) u).1 ∈ T.closingAddresses g c₀ x' ∧
          (placeSide (closingParent g c₀ (x :: t)) (x :: t) u).2 ∈ (stableScheme P R k).vertices
            (T.label (placeSide (closingParent g c₀ (x :: t)) (x :: t) u).1) := by
      rintro u (rfl | rfl)
      · rw [hs₁]
        refine ⟨hpar, ?_⟩
        show e.src.2 ∈ (stableScheme P R k).vertices (T.label (closingParent g c₀ (x :: t)))
        rw [hlab]
        exact hsv
      · rw [hd₁]
        exact ⟨ha, hdv⟩
    obtain ⟨h₁, h₂⟩ := pick_ends hpick'
    exact ⟨placeLink_heightStep _ hlab rfl hb hb' hW he hpick', hend _ h₁, hend _ h₂⟩

/-- **Closings have gain `0` under (H)** (proof of row 8): for a valid marking of the scheme of
row 8 on a well-formed tree whose links join partners, the chosen edges of the closing of a repeat
gain `0`. (H) gives a solution of the closing, a matching; each chosen edge keeps or lowers
values, and at each end of a chosen edge as many chosen edges enter as leave
(`closing_balanced`). -/
theorem gainOf_closingEdges_stable (hH : SatisfiesH P R) (hT : T.WellFormed)
    (hp : T.Partners P R) (hm : T.MarkingValid (stableScheme P R k) m)
    (h : T.IsRepeat (stableScheme P R k) m g c₀ x') :
    gainOf (T.closingEdges (stableScheme P R k) m g c₀ x') = 0 := by
  obtain ⟨-, -, hk₃, hk₄, -⟩ := h.key
  obtain ⟨θ, hθ⟩ := hH _ (isMatching_closing hT hp h.1 h.2.1 h.2.2.1 ⟨hk₃, hk₄⟩)
  have hs := closingEdges_spec hT hp h hθ
  refine gainOf_eq_zero_of_heightSteps (fun E hE => (hs E hE).1) fun E hE v hv => ?_
  have hv' : v.1 ∈ T.closingAddresses g c₀ x' ∧
      v.2 ∈ (stableScheme P R k).vertices (T.label v.1) := by
    rcases hv with rfl | rfl
    · exact (hs E hE).2.1
    · exact (hs E hE).2.2
  exact (closing_balanced hT hm h hv'.1 hv'.2).symm

end Placed

end AddressTree

end Matchings
end Contraction
