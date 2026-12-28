import TranscendentalSyntaxMathlib.Width.ContextChains
import TranscendentalSyntaxMathlib.Width.RoutePowers

/-!
# Repeating one context

Proposition 7.18 "Repeating one context" (RES-121) of Paper IV (Resources) at main c21fa109,
Section 7.8 ("Reductions"), its first claim, by the proof of Appendix A.6 ("Cycle rank one"): for
a context `C` whose closing is solvable, there are `n₀ ≥ 1` and `p ≥ 1` such that, for `n ≥ n₀`,
`G_{n+p}` is solvable exactly when `G_n` is (`exists_period`). The chains of parts that the
matchings `G_n` are made of, and their solutions, are in `Width/ContextChains.lean`.

* **The matching `G_n`** (`repeatMatching`): `A`, then `n` copies of `C` with instances of their
  own, then `B`, with links from `α` to `τ` in the first copy, from `β` in each copy to `τ` in the
  next, and from `β` in the last copy to `β'`; a link to an end given as `none` is left out. In the
  setting of the proposition (`RepeatSetting`) it is a matching for `n ≥ 1`
  (`isMatching_repeatMatching`), and it is solvable exactly when values at `α`, at the ends of the
  copies and at `β'` can be chosen part by part (`solvable_repeatMatching_iff`).
* **The closing** (`contextClosing`): `C` with the link from its bottom `β` to its top `τ`. When
  it is solvable, `C` has one value `z` at both ends (`exists_values_diag`), and so have any
  number of copies of `C` in a row (`copyValues_diag`).
* **The flow of the context** (`exists_flow_values`): when `C` is solvable, the pair `(u, u')` of
  the arguments at `τ` and at `β` under a principal unifier of its equations has as instances
  exactly the pairs of values of `C` at its two ends. It is the paper's `μ_1`.
* **The values of copies are those of the powers of the flow** (`realizes_powerTail_iff`): the
  path of the word of `n + 1` letters `(u, u')` realizes exactly the pairs of values at the ends
  of `n + 1` copies of `C`. So Proposition 7.19 "Route flows" (2) (RES-130), on flows
  (`powers_cover`), gives one finite list that covers, up to renaming, the pairs `μ_n` of all
  numbers of copies (`exists_coversCopies`).
* **Periodicity**, as in the proof (`exists_copyValues_period`): for a list `M` that
  covers them, the values at the ends of two numbers of copies among `1, …, |M| + 1` are the same
  relation, by the pigeonhole principle (`exists_eq_of_cover`), and from there on the relations
  repeat (`copyValues_period`).
* **Solvability**, as in the proof (`period_le_of_coversCopies`): the solvability of `G_n`
  depends on `n` only through the values at the ends of `n` copies, so it repeats too, with
  `n₀ + p ≤ |M| + 1`.

**Readings.**
* `P` is any family of clauses, of any index type, over symbols of any type, with no weights:
  this generalises "a finite programme over the infinite set of symbols of Paper III, whatever its
  weights". Solvability alone is used, so no ground term, symbol or constant is needed.
* The paper's context is a tree matching with two different free occurrences, its top `τ` and its
  bottom `β`, whose positions are partners (Section 7.8, before Proposition 7.17), and `A` and `B`
  are tree matchings with no common instance. Here `C`, `A` and `B` are any matchings
  (`IsContext`, `RepeatSetting`): the proof uses the free occurrences, the partners and the single
  links between the parts, not the trees. The parts have no common instance because the instances
  of each part come after those of the parts before it.
* Two occurrences are partners on `R` when the literals there are complementary, of a symbol in
  `R` (`LinkPartners`), as at the two ends of a link of a matching.
* An empty `A` is the end `α = none`: no link joins `A` to the first copy. Then `A` may be any
  matching, solved apart from the rest; the paper's empty `A` is the one with no instance.
  Likewise for `B` and `β'`.
* The paper's `μ_i` is the pair of the arguments at the two ends of `i` copies under a principal
  unifier, up to renaming, and `μ_{i+1}` is computed from `μ_i` by one unification. Here the
  values at the ends of `i` copies form a relation, the `i`-th power of the values of `C`
  (`Part.copyValues`), and a pair is a `μ_i` when its instances are that relation; two such pairs
  are variants.
* The paper's bound `N` counts the pairs, up to renaming, of terms of height at most the least
  height of the closing whose symbols occur in the arguments of `C`. Here any list that covers the
  pairs `μ_i` up to renaming plays its part (`CoversCopies`), and `powers_cover` gives one.
* That `n₀`, `p` and the bound are computed from `A`, `B` and `C` is not formalised: the theorems
  state their existence, with `n₀ + p ≤ |M| + 1` for a list `M` that covers the pairs `μ_i`. The
  second claim, on the least heights of the solvable `G_n`, is in
  `Width/RepeatingContextHeights.lean`.

Uses, from the core: `Interaction` with `instances`, `links`, `endpoints`, `literal`, `argument`,
`equations`, `Solvable`, `mem_endpoints`, `argument_eq_some`, `inst_lt_of_literal_eq_some` and
`solves_equations_iff`; `Occurrence` with `inst`, `relabel` and `relabel_inst`; `Literal.symbol`,
`Literal.arg`, `Literal.Complementary`; `Clause`; `slot`; `Term` with `rename`, `subst`,
`subst_pair`, `subst_comp` and `pair.inj`; `FiniteUnification.Solves`,
`Solves.compose`, `compose`, `FactorsThrough.subst_eq`; `ResourceClosure.principal_exists`;
`GroundBasis.Instance`, `Instance.trans`, `Variant`; `ResourcePath.Path` with `one`, `cons` and
`realizes`. From this package: `Width/ContextChains.lean` (`Part`, `Part.join`,
`Part.joinLinks`, `Part.join_links`, `Part.join_entry`, `Part.join_exit`, `Part.mem_joinLinks`,
`Part.joinLinks_none_left`, `Part.joinLinks_none_right`, `Part.relabel_add_injective`,
`Part.literal_join_of_lt`, `Part.literal_join_shift`, `Part.endpoints_join`, `Part.InRange`,
`Part.Values`, `Part.ValuesAt`, `Part.values_join`, `Part.chain`, `Part.chain_entry`,
`Part.inRange_chain`, `Part.copyValues`, `Part.copyValues_succ'`, `Part.values_chain`,
`Part.values_entry_none`, `Part.values_exit_none`), `Width/Matchings.lean` (`IsMatching`,
`IsMatching.partners`, `IsMatching.disjoint`), `Width/MatchingComponents.lean`
(`IsMatching.inst_lt`), `Width/RoutePowers.lean` (`powerTail`, `powers_cover`),
`Width/ProgrammeWords.lean` (`pathOfWord`), `Width/SharedValues.lean`
(`exists_flowOf_of_realizes`), `Width/DisjointProducts.lean` (`realizes_one_iff`),
`Width/RenamingApart.lean` (`realizes_cons_iff`) and `Width/ClosingRotation.lean` (`FlowCloses`,
`flowCloses_iff`). From Mathlib: `Finset.range`, `Finset.card_range`, `Finset.mem_range`,
`Finset.mem_coe`, `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`, `List.toFinset`,
`List.mem_toFinset`, `List.toFinset_card_le`, `List.Nodup.map`, `List.nodup_singleton`,
`Nat.le_induction`. From Lean's library, besides the rules of equality and of the connectives:
`Option.mem_def`, `Option.some.inj`, `Option.map_eq_some_iff`, `List.mem_append`, `List.mem_map`,
`List.mem_cons`, `List.mem_singleton`, `List.mem_flatMap`, `List.nodup_append`, `List.nodup_cons`,
`List.flatMap_cons`, `List.flatMap_nil`, `List.append_nil`, `List.forall_mem_append`,
`List.forall_mem_singleton`, `Nat.lt_succ_of_le`, `Nat.lt_or_gt_of_ne`, `exists_congr`,
`and_congr`, `and_congr_left'`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification GroundBasis ResourcePath ResourceClosure GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v} {P : ι → Clause Symbol} {R : Symbol → Prop}

/-! ## The matchings `G_n` -/

/-- **Partners on `R`** at an occurrence `o` of `Γ` and an occurrence `o'` of `Δ`: the literals
there are complementary, of a symbol in `R`, as at the two ends of a link of a matching. -/
def LinkPartners (P : ι → Clause Symbol) (R : Symbol → Prop)
    (Γ Δ : TranscendentalSyntax.Interaction ι) (o o' : Occurrence) : Prop :=
  ∃ a b, Γ.literal P o = some a ∧ Δ.literal P o' = some b ∧ R a.symbol ∧ a.Complementary b

/-- Partners stay partners at an occurrence that holds the same literal. -/
theorem LinkPartners.of_literal_eq {Γ Γ' Δ : TranscendentalSyntax.Interaction ι}
    {o o' o'' : Occurrence} (h : LinkPartners P R Γ Δ o o'')
    (e : Γ'.literal P o' = Γ.literal P o) : LinkPartners P R Γ' Δ o' o'' :=
  let ⟨a, b, ha, hb, hR, hc⟩ := h
  ⟨a, b, e.trans ha, hb, hR, hc⟩

/-- The occurrence of a link of a matching lies at one of its instances. -/
theorem IsMatching.endpoint_lt {Γ : TranscendentalSyntax.Interaction ι}
    (hΓ : IsMatching P R Γ) {o : Occurrence} (ho : o ∈ Γ.endpoints) :
    o.inst < Γ.instances.length := by
  obtain ⟨l, hl, rfl | rfl⟩ := Interaction.mem_endpoints.mp ho
  exacts [(hΓ.inst_lt hl).1, (hΓ.inst_lt hl).2]

/-- **A context** (Paper IV, Section 7.8, before Proposition 7.17), with no tree required: a
matching `C` with two different free occurrences, its top `τ` and its bottom `β`, whose literals
are partners on `R`. The contexts of tree matchings of the proof of Proposition 7.17, on address
trees, are `AddressTree.context` of `Width/TreeParts.lean`, contexts by
`AddressTree.isContext_context` (`Width/RepeatingContextHeights.lean`). -/
structure IsContext (P : ι → Clause Symbol) (R : Symbol → Prop)
    (C : TranscendentalSyntax.Interaction ι) (τ β : Occurrence) : Prop where
  /-- `C` is a matching. -/
  isMatching : IsMatching P R C
  /-- The top and the bottom are different occurrences. -/
  top_ne_bottom : τ ≠ β
  /-- No link of `C` ends at the top. -/
  top_free : τ ∉ C.endpoints
  /-- No link of `C` ends at the bottom. -/
  bottom_free : β ∉ C.endpoints
  /-- The literals at the bottom and at the top are partners on `R`. -/
  partners : LinkPartners P R C C β τ

/-- **The setting of Proposition 7.18**, with no tree required: `C` is a context with top `τ` and
bottom `β`; `A` and `B` are matchings; `α`, when given, is a free occurrence of `A` whose literal
is a partner on `R` of that at `τ`; and `β'`, when given, is a free occurrence of `B` whose
literal is a partner on `R` of that at `β`. -/
structure RepeatSetting (P : ι → Clause Symbol) (R : Symbol → Prop)
    (A : TranscendentalSyntax.Interaction ι) (α : Option Occurrence)
    (C : TranscendentalSyntax.Interaction ι) (τ β : Occurrence)
    (B : TranscendentalSyntax.Interaction ι) (β' : Option Occurrence) : Prop where
  /-- `C` is a context with top `τ` and bottom `β`. -/
  context : IsContext P R C τ β
  /-- `A` is a matching. -/
  left : IsMatching P R A
  /-- No link of `A` ends at `α`. -/
  left_free : ∀ a ∈ α, a ∉ A.endpoints
  /-- The literal at `α` is a partner on `R` of that at `τ`. -/
  left_partners : ∀ a ∈ α, LinkPartners P R A C a τ
  /-- `B` is a matching. -/
  right : IsMatching P R B
  /-- No link of `B` ends at `β'`. -/
  right_free : ∀ b ∈ β', b ∉ B.endpoints
  /-- The literal at `β` is a partner on `R` of that at `β'`. -/
  right_partners : ∀ b ∈ β', LinkPartners P R C B β b

/-- The chain of `A`, left at `α`, and of `n` copies of `C`, each entered at `τ` and left at
`β`. -/
abbrev leftChain (A : TranscendentalSyntax.Interaction ι) (α : Option Occurrence)
    (C : TranscendentalSyntax.Interaction ι) (τ β : Occurrence) (n : Nat) : Part ι :=
  Part.chain ⟨A, none, α⟩ ⟨C, some τ, some β⟩ n

/-- **The matching `G_n`** of Proposition 7.18: `A`, then `n` copies of `C`, then `B`; with links
from `α` to `τ` in the first copy, from `β` in each copy to `τ` in the next, and from `β` in the
last copy to `β'`. A link to an end given as `none` is left out. -/
def repeatMatching (A : TranscendentalSyntax.Interaction ι) (α : Option Occurrence)
    (C : TranscendentalSyntax.Interaction ι) (τ β : Occurrence)
    (B : TranscendentalSyntax.Interaction ι) (β' : Option Occurrence) (n : Nat) :
    TranscendentalSyntax.Interaction ι :=
  ((leftChain A α C τ β n).join ⟨B, β', none⟩).body

/-- **A join of matchings is a matching** when the link between them, if any, joins two free
occurrences whose literals are partners on `R`. -/
theorem isMatching_join {p q : Part ι} (hp : IsMatching P R p.body)
    (hq : IsMatching P R q.body) (he : ∀ e ∈ p.exit, e ∉ p.body.endpoints)
    (hf : ∀ f ∈ q.entry, f ∉ q.body.endpoints)
    (hl : ∀ e ∈ p.exit, ∀ f ∈ q.entry, LinkPartners P R p.body q.body e f) :
    IsMatching P R (p.join q).body := by
  have hne : ∀ a b : Occurrence, a.inst < b.inst → a ≠ b := fun a b h e => by
    subst e
    omega
  refine ⟨fun l hl' => ?_, ?_⟩
  · rw [Part.join_links, List.mem_append, List.mem_append, List.mem_map] at hl'
    rcases hl' with hl' | ⟨l₀, hl₀, rfl⟩ | hl'
    · obtain ⟨a, b, ha, hb, hR, hc⟩ := hp.partners l hl'
      exact ⟨a, b, (Part.literal_join_of_lt (Interaction.inst_lt_of_literal_eq_some ha)).trans ha,
        (Part.literal_join_of_lt (Interaction.inst_lt_of_literal_eq_some hb)).trans hb, hR, hc⟩
    · obtain ⟨a, b, ha, hb, hR, hc⟩ := hq.partners l₀ hl₀
      exact ⟨a, b, (Part.literal_join_shift p q l₀.1).trans ha,
        (Part.literal_join_shift p q l₀.2).trans hb, hR, hc⟩
    · obtain ⟨e, he', f, hf', rfl⟩ := Part.mem_joinLinks.mp hl'
      obtain ⟨a, b, ha, hb, hR, hc⟩ := hl e he' f hf'
      exact ⟨a, b, (Part.literal_join_of_lt (Interaction.inst_lt_of_literal_eq_some ha)).trans ha,
        (Part.literal_join_shift p q f).trans hb, hR, hc⟩
  · rw [Part.endpoints_join]
    have hqs : (q.body.endpoints.map fun o => o.relabel (p.body.instances.length + ·)).Nodup :=
      hq.disjoint.map (Part.relabel_add_injective _)
    have hge : ∀ o ∈ q.body.endpoints.map (fun o => o.relabel (p.body.instances.length + ·)),
        p.body.instances.length ≤ o.inst := by
      intro o ho
      obtain ⟨o₀, -, rfl⟩ := List.mem_map.mp ho
      simp
    have hpq : ∀ a ∈ p.body.endpoints,
        ∀ b ∈ q.body.endpoints.map (fun o => o.relabel (p.body.instances.length + ·)), a ≠ b :=
      fun a ha b hb => hne a b (by have := hp.endpoint_lt ha; have := hge b hb; omega)
    cases hx : p.exit with
    | none =>
      rw [Part.joinLinks_none_left, List.flatMap_nil, List.append_nil]
      exact List.nodup_append.mpr ⟨hp.disjoint, hqs, hpq⟩
    | some e =>
      cases hy : q.entry with
      | none =>
        rw [Part.joinLinks_none_right, List.flatMap_nil, List.append_nil]
        exact List.nodup_append.mpr ⟨hp.disjoint, hqs, hpq⟩
      | some f =>
        simp only [Part.joinLinks, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        obtain ⟨a₁, -, ha₁, -⟩ := hl e (Option.mem_def.mpr hx) f (Option.mem_def.mpr hy)
        have heI := Interaction.inst_lt_of_literal_eq_some ha₁
        have hef : e ≠ f.relabel (p.body.instances.length + ·) := hne _ _ (by simp; omega)
        refine List.nodup_append.mpr ⟨hp.disjoint, List.nodup_append.mpr
          ⟨hqs, List.nodup_cons.mpr ⟨by simpa using hef, List.nodup_singleton _⟩, ?_⟩, ?_⟩
        · intro a ha b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact (hne _ _ (by have := hge a ha; omega)).symm
          · rw [List.mem_singleton] at hb
            subst hb
            obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
            intro h
            exact hf f (Option.mem_def.mpr hy) (Part.relabel_add_injective _ h ▸ ha₀)
        · intro a ha b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hpq a ha b hb
          · rcases List.mem_cons.mp hb with rfl | hb
            · intro h
              subst h
              exact he _ (Option.mem_def.mpr hx) ha
            · rw [List.mem_singleton] at hb
              subst hb
              exact hne _ _ (by have := hp.endpoint_lt ha; simp; omega)

/-- **The exit of a join is free** when that of its second part is free there and differs from
its entry. -/
theorem exit_free_join {p q : Part ι} (hp : IsMatching P R p.body)
    (hpe : ∀ e ∈ p.exit, e.inst < p.body.instances.length)
    (hq : ∀ e ∈ q.exit, e ∉ q.body.endpoints) (hne : ∀ e ∈ q.exit, ∀ f ∈ q.entry, e ≠ f) :
    ∀ e ∈ (p.join q).exit, e ∉ (p.join q).body.endpoints := by
  intro e' he' hmem
  rw [Part.join_exit] at he'
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp he')
  rw [Part.endpoints_join] at hmem
  rcases List.mem_append.mp hmem with h | h
  · have := hp.endpoint_lt h
    simp only [Occurrence.relabel_inst] at this
    omega
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨o, ho, heq⟩ := List.mem_map.mp h
      exact hq e he (Part.relabel_add_injective _ heq ▸ ho)
    · obtain ⟨l, hl, hol⟩ := List.mem_flatMap.mp h
      obtain ⟨x, hx, y, hy, rfl⟩ := Part.mem_joinLinks.mp hl
      rcases List.mem_cons.mp hol with hol | hol
      · have h₁ : (e.relabel (p.body.instances.length + ·)).inst = x.inst :=
          congrArg Occurrence.inst hol
        have := hpe x hx
        simp only [Occurrence.relabel_inst] at h₁
        omega
      · exact hne e he y hy (Part.relabel_add_injective _ (List.mem_singleton.mp hol))

/-- **The chain of `A` and `n` copies of `C`** is a matching whose exit, when given, is free and
holds a literal that is a partner on `R` of that at `τ`; for `n ≥ 1` its exit is given and holds
the literal at `β`. -/
theorem leftChain_spec {A C B : TranscendentalSyntax.Interaction ι} {α β' : Option Occurrence}
    {τ β : Occurrence} (h : RepeatSetting P R A α C τ β B β') (n : Nat) :
    IsMatching P R (leftChain A α C τ β n).body ∧
      (∀ e ∈ (leftChain A α C τ β n).exit, e ∉ (leftChain A α C τ β n).body.endpoints ∧
        LinkPartners P R (leftChain A α C τ β n).body C e τ) ∧
      (1 ≤ n → ∃ e, (leftChain A α C τ β n).exit = some e ∧
        (leftChain A α C τ β n).body.literal P e = C.literal P β) := by
  induction n with
  | zero =>
    exact ⟨h.left, fun e he => ⟨h.left_free e he, h.left_partners e he⟩,
      fun h0 => absurd h0 (by decide)⟩
  | succ n ih =>
    obtain ⟨hm, hx, -⟩ := ih
    have hlit : (leftChain A α C τ β (n + 1)).body.literal P
        (β.relabel ((leftChain A α C τ β n).body.instances.length + ·)) = C.literal P β :=
      Part.literal_join_shift (leftChain A α C τ β n) ⟨C, some τ, some β⟩ β
    refine ⟨isMatching_join (p := leftChain A α C τ β n) (q := ⟨C, some τ, some β⟩) hm
      h.context.isMatching (fun e he => (hx e he).1) ?_ ?_, fun e he => ?_,
      fun _ => ⟨_, rfl, hlit⟩⟩
    · intro f hf
      cases Option.some.inj (Option.mem_def.mp hf)
      exact h.context.top_free
    · intro e he f hf
      cases Option.some.inj (Option.mem_def.mp hf)
      exact (hx e he).2
    · cases Option.some.inj (Option.mem_def.mp he)
      refine ⟨exit_free_join (p := leftChain A α C τ β n) (q := ⟨C, some τ, some β⟩) hm
        (fun e he => ?_) ?_ ?_ _ (Option.mem_def.mpr rfl), h.context.partners.of_literal_eq hlit⟩
      · obtain ⟨a, -, ha, -⟩ := (hx e he).2
        exact Interaction.inst_lt_of_literal_eq_some ha
      · intro e he
        cases Option.some.inj (Option.mem_def.mp he)
        exact h.context.bottom_free
      · intro e he f hf
        cases Option.some.inj (Option.mem_def.mp he)
        cases Option.some.inj (Option.mem_def.mp hf)
        exact h.context.top_ne_bottom.symm

/-- **`G_n` is a matching** (Proposition 7.18, its setup, with no tree required): for `n ≥ 1`, in
the setting of the proposition. -/
theorem isMatching_repeatMatching {A C B : TranscendentalSyntax.Interaction ι}
    {α β' : Option Occurrence} {τ β : Occurrence} (h : RepeatSetting P R A α C τ β B β')
    {n : Nat} (hn : 1 ≤ n) : IsMatching P R (repeatMatching A α C τ β B β' n) := by
  obtain ⟨hm, hx, he⟩ := leftChain_spec h n
  obtain ⟨e, he₁, he₂⟩ := he hn
  refine isMatching_join (p := leftChain A α C τ β n) (q := ⟨B, β', none⟩) hm h.right
    (fun e' he' => (hx e' he').1) h.right_free ?_
  intro e' he' b hb
  rw [he₁] at he'
  cases Option.some.inj (Option.mem_def.mp he')
  exact (h.right_partners b hb).of_literal_eq he₂

/-- The links and the ends of the parts of the setting lie at their instances. -/
theorem RepeatSetting.inRange {A C B : TranscendentalSyntax.Interaction ι}
    {α β' : Option Occurrence} {τ β : Occurrence} (h : RepeatSetting P R A α C τ β B β') :
    Part.InRange ⟨A, none, α⟩ ∧ Part.InRange ⟨C, some τ, some β⟩ := by
  obtain ⟨a, b, ha, hb, -⟩ := h.context.partners
  refine ⟨⟨fun o ho => h.left.endpoint_lt ho, (fun _ he => nomatch he), fun e he => ?_⟩,
    ⟨fun o ho => h.context.isMatching.endpoint_lt ho, fun e he => ?_, fun e he => ?_⟩⟩
  · obtain ⟨a, -, ha, -⟩ := h.left_partners e he
    exact Interaction.inst_lt_of_literal_eq_some ha
  · cases Option.some.inj (Option.mem_def.mp he)
    exact Interaction.inst_lt_of_literal_eq_some hb
  · cases Option.some.inj (Option.mem_def.mp he)
    exact Interaction.inst_lt_of_literal_eq_some ha

/-- **`G_n` is solvable exactly when values can be chosen part by part**: a value `x` at `α` under
a unifier of `A`, values `x` at `τ` in the first copy and `z` at `β` in the last under unifiers of
the `n` copies of `C` that agree at their links, and the value `z` at `β'` under a unifier of `B`.
-/
theorem solvable_repeatMatching_iff {A C B : TranscendentalSyntax.Interaction ι}
    {α β' : Option Occurrence} {τ β : Occurrence} (h : RepeatSetting P R A α C τ β B β')
    (n : Nat) : (repeatMatching A α C τ β B β' n).Solvable P ↔
      ∃ x z, Part.ValuesAt P A α x ∧ Part.copyValues P ⟨C, some τ, some β⟩ n x z ∧
        Part.ValuesAt P B β' z := by
  obtain ⟨ha, hc⟩ := h.inRange
  have hs : (repeatMatching A α C τ β B β' n).Solvable P ↔
      Part.Values P ((leftChain A α C τ β n).join ⟨B, β', none⟩) (.var 0) (.var 0) := by
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨ρ, hρ, fun e he => ?_, fun _ he => nomatch he⟩
      rw [Part.join_entry, Part.chain_entry] at he
      exact nomatch he
    · rintro ⟨ρ, hρ, -⟩
      exact ⟨ρ, hρ⟩
  rw [hs, Part.values_join (Part.inRange_chain ha hc n)]
  constructor
  · rintro ⟨z, hz, hzv⟩
    obtain ⟨x, hx, hxz⟩ := (Part.values_chain ha hc n).mp hz
    exact ⟨x, z, Part.values_entry_none.mp hx, hxz, Part.values_exit_none.mp hzv⟩
  · rintro ⟨x, z, hx, hxz, hzv⟩
    exact ⟨z, (Part.values_chain ha hc n).mpr ⟨x, Part.values_entry_none.mpr hx, hxz⟩,
      Part.values_exit_none.mpr hzv⟩

/-! ## Periodicity -/

/-- **The closing of a context**: `C` with the link from its bottom `β` to its top `τ`; on address
trees, `AddressTree.closeWith` (`Width/TreeParts.lean`), which gives `AddressTree.closing`. -/
def contextClosing (C : TranscendentalSyntax.Interaction ι) (τ β : Occurrence) :
    TranscendentalSyntax.Interaction ι :=
  { instances := C.instances
    links := C.links ++ [(β, τ)] }

/-- The arguments of the closing of a context are those of the context. -/
theorem argument_contextClosing (C : TranscendentalSyntax.Interaction ι) (τ β o : Occurrence) :
    (contextClosing C τ β).argument P o = C.argument P o := rfl

/-- **The equations of the closing**: a substitution solves them exactly when it solves those of
the context and gives the arguments at the bottom and at the top one value. -/
theorem solves_contextClosing_iff {C : TranscendentalSyntax.Interaction ι} {τ β : Occurrence}
    {ρ : Nat → Term Symbol} :
    Solves ((contextClosing C τ β).equations P) ρ ↔ Solves (C.equations P) ρ ∧
      ∀ s t, C.argument P β = some s → C.argument P τ = some t → s.subst ρ = t.subst ρ := by
  have hl : (contextClosing C τ β).links = C.links ++ [(β, τ)] := rfl
  simp only [Interaction.solves_equations_iff, hl, argument_contextClosing,
    List.forall_mem_append, List.forall_mem_singleton]

/-- **A context whose closing is solvable has one value at both ends.** -/
theorem exists_values_diag {C : TranscendentalSyntax.Interaction ι} {τ β : Occurrence}
    (hC : IsContext P R C τ β) (hc : (contextClosing C τ β).Solvable P) :
    ∃ z, Part.Values P ⟨C, some τ, some β⟩ z z := by
  obtain ⟨ρ, hρ⟩ := hc
  obtain ⟨hs, hl⟩ := solves_contextClosing_iff.mp hρ
  obtain ⟨a, b, ha, hb, -⟩ := hC.partners
  have hβ : C.argument P β = some (a.arg.rename (slot β.inst)) :=
    Interaction.argument_eq_some.mpr ⟨a, ha, rfl⟩
  have hτ : C.argument P τ = some (b.arg.rename (slot τ.inst)) :=
    Interaction.argument_eq_some.mpr ⟨b, hb, rfl⟩
  refine ⟨(b.arg.rename (slot τ.inst)).subst ρ, ρ, hs, ?_, ?_⟩
  · intro e he s hs'
    cases Option.some.inj (Option.mem_def.mp he)
    cases Option.some.inj (hτ.symm.trans hs')
    rfl
  · intro e he s hs'
    cases Option.some.inj (Option.mem_def.mp he)
    cases Option.some.inj (hβ.symm.trans hs')
    exact hl _ _ hβ hτ

/-- **Closings bound chains**, the fourth fact of the proof, on values: if `c` has one value `z`
at both ends, so have any number of copies of `c` in a row. -/
theorem copyValues_diag {c : Part ι} {z : Term Symbol} (hz : Part.Values P c z z) :
    ∀ n, Part.copyValues P c n z z
  | 0 => rfl
  | n + 1 => ⟨z, hz, copyValues_diag hz n⟩

/-- A part with values at its ends is solvable. -/
theorem solvable_of_values {c : Part ι} {x z : Term Symbol} (h : Part.Values P c x z) :
    c.body.Solvable P :=
  let ⟨ρ, hρ, _⟩ := h
  ⟨ρ, hρ⟩

/-- **The flow of a solvable context** (the paper's `μ_1`): the pair `(u, u')` of the arguments at
`τ` and at `β` under a principal unifier of the equations of `C`, whose instances are exactly the
pairs of values of `C` at its top and its bottom. -/
theorem exists_flow_values {C : TranscendentalSyntax.Interaction ι} {τ β : Occurrence}
    (hC : IsContext P R C τ β) (hs : C.Solvable P) :
    ∃ u u' : Term Symbol, ∀ x y,
      Instance (.pair x y) (.pair u u') ↔ Part.Values P ⟨C, some τ, some β⟩ x y := by
  obtain ⟨θ, hθ⟩ := principal_exists hs
  obtain ⟨a, b, ha, hb, -⟩ := hC.partners
  have hβ : C.argument P β = some (a.arg.rename (slot β.inst)) :=
    Interaction.argument_eq_some.mpr ⟨a, ha, rfl⟩
  have hτ : C.argument P τ = some (b.arg.rename (slot τ.inst)) :=
    Interaction.argument_eq_some.mpr ⟨b, hb, rfl⟩
  refine ⟨(b.arg.rename (slot τ.inst)).subst θ, (a.arg.rename (slot β.inst)).subst θ,
    fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨σ, hσ⟩
    rw [Term.subst_pair] at hσ
    obtain ⟨h₁, h₂⟩ := Term.pair.inj hσ
    refine ⟨compose θ σ, hθ.1.compose σ, ?_, ?_⟩
    · intro e he s hs'
      cases Option.some.inj (Option.mem_def.mp he)
      cases Option.some.inj (hτ.symm.trans hs')
      exact (Term.subst_comp θ σ _).symm.trans h₁
    · intro e he s hs'
      cases Option.some.inj (Option.mem_def.mp he)
      cases Option.some.inj (hβ.symm.trans hs')
      exact (Term.subst_comp θ σ _).symm.trans h₂
  · rintro ⟨ρ, hρ, hx, hy⟩
    obtain ⟨σ, hσ⟩ := hθ.2 ρ hρ
    have e₁ := hx τ (Option.mem_def.mpr rfl) _ hτ
    have e₂ := hy β (Option.mem_def.mpr rfl) _ hβ
    refine ⟨σ, ?_⟩
    rw [Term.subst_pair, ← FactorsThrough.subst_eq hσ, ← FactorsThrough.subst_eq hσ, e₁, e₂]

/-- **The values of `n + 1` copies are realized by the word of `n + 1` letters `(u, u')`**, for a
pair `(u, u')` whose instances are the values of one copy: the pairs of values at the ends of
`n + 1` copies in a row are exactly those that the path of the word realizes. -/
theorem realizes_powerTail_iff {c : Part ι} {u u' : Term Symbol}
    (hμ : ∀ x y, Instance (.pair x y) (.pair u u') ↔ Part.Values P c x y) (n : Nat)
    {x y : Term Symbol} :
    (pathOfWord (fun _ : Unit => (u, u')) () (powerTail () [] n)).realizes x y ↔
      Part.copyValues P c (n + 1) x y := by
  induction n generalizing x with
  | zero =>
    change (Path.one u u').realizes x y ↔ ∃ z, Part.Values P c x z ∧ z = y
    rw [realizes_one_iff, hμ]
    exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  | succ n ih =>
    change (Path.cons u u' (pathOfWord (fun _ : Unit => (u, u')) () (powerTail () [] n))).realizes
        x y ↔ ∃ z, Part.Values P c x z ∧ Part.copyValues P c (n + 1) z y
    rw [realizes_cons_iff]
    exact exists_congr fun z => and_congr (hμ x z) ih

/-- **A list covering the pairs of values at the ends of copies of `C`**, up to renaming: for
each `n`, every pair `(a, b)` whose instances are the pairs of values at the ends of `n + 1`
copies of `C` in a row (the paper's `μ_{n+1}`) is a variant of a term of `M`. -/
def CoversCopies (P : ι → Clause Symbol) (C : TranscendentalSyntax.Interaction ι)
    (τ β : Occurrence) (M : List (Term Symbol)) : Prop :=
  ∀ n (a b : Term Symbol), (∀ x y, Instance (.pair x y) (.pair a b) ↔
    Part.copyValues P ⟨C, some τ, some β⟩ (n + 1) x y) → ∃ G ∈ M, Variant (.pair a b) G

/-- **The pairs `μ_n` are finitely many, up to renaming**, when the closing of the context is
solvable: Proposition 7.19 "Route flows" (2) (RES-130), on flows (`powers_cover`), for the word
`μ_1`. -/
theorem exists_coversCopies {C : TranscendentalSyntax.Interaction ι} {τ β : Occurrence}
    (hC : IsContext P R C τ β) (hc : (contextClosing C τ β).Solvable P) :
    ∃ M, CoversCopies P C τ β M := by
  obtain ⟨z, hz⟩ := exists_values_diag hC hc
  obtain ⟨u, u', hμ⟩ := exists_flow_values hC (solvable_of_values hz)
  have hcl : FlowCloses (pathOfWord (fun _ : Unit => (u, u')) () []) :=
    (flowCloses_iff _).mpr ⟨z, (realizes_one_iff u u' z z).mpr ((hμ z z).mpr hz)⟩
  obtain ⟨M, hM⟩ := powers_cover (fun _ : Unit => (u, u')) () [] hcl
  exact ⟨M, fun n a b hab =>
    hM n a b fun x y => (hab x y).trans (realizes_powerTail_iff hμ n).symm⟩

/-- **Pigeonhole on relations**: if each relation `r n` is the set of instances of a term of `M`,
two of `r 0, …, r |M|` are equal. -/
theorem exists_eq_of_cover {r : Nat → Term Symbol → Term Symbol → Prop} {M : List (Term Symbol)}
    (h : ∀ n, ∃ G ∈ M, ∀ x y, r n x y ↔ Instance (.pair x y) G) :
    ∃ i j, i < j ∧ j ≤ M.length ∧ ∀ x y, r i x y ↔ r j x y := by
  classical
  choose g hgM hg using h
  obtain ⟨i, hi, j, hj, hne, hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (M.length + 1)) (t := M.toFinset) (f := g)
    (by rw [Finset.card_range]; exact Nat.lt_succ_of_le (List.toFinset_card_le M))
    (fun n _ => Finset.mem_coe.mpr (List.mem_toFinset.mpr (hgM n)))
  rw [Finset.mem_range] at hi hj
  have hr : ∀ x y, r i x y ↔ r j x y := fun x y => by rw [hg i, hg j, hij]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, by omega, hr⟩
  · exact ⟨j, i, h, by omega, fun x y => (hr x y).symm⟩

/-- **The values of copies repeat**: if `n₀ + p` copies have the values of `n₀` copies, so have
`n + p` copies those of `n` copies, for every `n ≥ n₀`. -/
theorem copyValues_period {c : Part ι} {n₀ p : Nat}
    (h : ∀ x y, Part.copyValues P c (n₀ + p) x y ↔ Part.copyValues P c n₀ x y) :
    ∀ n, n₀ ≤ n → ∀ x y, Part.copyValues P c (n + p) x y ↔ Part.copyValues P c n x y := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    intro x y
    rw [show n + 1 + p = n + p + 1 by omega, Part.copyValues_succ', Part.copyValues_succ']
    exact exists_congr fun w => and_congr_left' (ih x w)

/-- **Periodicity**, the paragraph "Periodicity" of the proof of Proposition 7.18 (RES-121): for a
list `M` that covers the pairs `μ_n` up to renaming, there are `n₀ ≥ 1` and `p ≥ 1` with
`n₀ + p ≤ |M| + 1` such that, for `n ≥ n₀`, `n + p` copies of `C` have the values of `n` copies
at their ends, that is, `μ_{n+p} = μ_n` up to renaming. -/
theorem exists_copyValues_period {C : TranscendentalSyntax.Interaction ι} {τ β : Occurrence}
    (hC : IsContext P R C τ β) (hc : (contextClosing C τ β).Solvable P) {M : List (Term Symbol)}
    (hM : CoversCopies P C τ β M) :
    ∃ n₀ ≥ 1, ∃ p ≥ 1, n₀ + p ≤ M.length + 1 ∧ ∀ n ≥ n₀, ∀ x y,
      (Part.copyValues P ⟨C, some τ, some β⟩ (n + p) x y ↔
        Part.copyValues P ⟨C, some τ, some β⟩ n x y) := by
  obtain ⟨z, hz⟩ := exists_values_diag hC hc
  obtain ⟨u, u', hμ⟩ := exists_flow_values hC (solvable_of_values hz)
  have hcov : ∀ n, ∃ G ∈ M, ∀ x y, Part.copyValues P ⟨C, some τ, some β⟩ (n + 1) x y ↔
      Instance (.pair x y) G := by
    intro n
    obtain ⟨a, b, hab⟩ :=
      exists_flowOf_of_realizes ((realizes_powerTail_iff hμ n).mpr (copyValues_diag hz (n + 1)))
    have hab' : ∀ x y, Instance (.pair x y) (.pair a b) ↔
        Part.copyValues P ⟨C, some τ, some β⟩ (n + 1) x y :=
      fun x y => (hab x y).trans (realizes_powerTail_iff hμ n)
    obtain ⟨G, hG, hv⟩ := hM n a b hab'
    exact ⟨G, hG, fun x y =>
      (hab' x y).symm.trans ⟨fun hi => hi.trans hv.1, fun hi => hi.trans hv.2⟩⟩
  obtain ⟨i, j, hij, hjM, hr⟩ :=
    exists_eq_of_cover (r := fun n => Part.copyValues P ⟨C, some τ, some β⟩ (n + 1)) hcov
  have hper : ∀ x y, Part.copyValues P ⟨C, some τ, some β⟩ (i + 1 + (j - i)) x y ↔
      Part.copyValues P ⟨C, some τ, some β⟩ (i + 1) x y := by
    intro x y
    rw [show i + 1 + (j - i) = j + 1 by omega]
    exact (hr x y).symm
  exact ⟨i + 1, by omega, j - i, by omega, by omega, fun n hn => copyValues_period hper n hn⟩

/-- **Proposition 7.18 "Repeating one context", first claim, with a bound** (RES-121), by the
paragraph "Solvability" of its proof: for a list `M` that covers the pairs `μ_n` up to
renaming, there are `n₀ ≥ 1` and `p ≥ 1` with `n₀ + p ≤ |M| + 1` such that, for `n ≥ n₀`,
`G_{n+p}` is solvable exactly when `G_n` is. -/
theorem period_le_of_coversCopies {A C B : TranscendentalSyntax.Interaction ι}
    {α β' : Option Occurrence} {τ β : Occurrence} (h : RepeatSetting P R A α C τ β B β')
    (hc : (contextClosing C τ β).Solvable P) {M : List (Term Symbol)}
    (hM : CoversCopies P C τ β M) :
    ∃ n₀ ≥ 1, ∃ p ≥ 1, n₀ + p ≤ M.length + 1 ∧ ∀ n ≥ n₀,
      ((repeatMatching A α C τ β B β' (n + p)).Solvable P ↔
        (repeatMatching A α C τ β B β' n).Solvable P) := by
  obtain ⟨n₀, hn₀, p, hp, hle, hper⟩ := exists_copyValues_period h.context hc hM
  refine ⟨n₀, hn₀, p, hp, hle, fun n hn => ?_⟩
  rw [solvable_repeatMatching_iff h, solvable_repeatMatching_iff h]
  simp only [hper n hn]

/-- **Proposition 7.18 "Repeating one context", first claim** (RES-121): in the setting of the
proposition, with no tree required, for a context `C` whose closing is solvable, there are
`n₀ ≥ 1` and `p ≥ 1` such that, for `n ≥ n₀`, `G_{n+p}` is solvable exactly when `G_n` is. -/
theorem exists_period {A C B : TranscendentalSyntax.Interaction ι} {α β' : Option Occurrence}
    {τ β : Occurrence} (h : RepeatSetting P R A α C τ β B β')
    (hc : (contextClosing C τ β).Solvable P) :
    ∃ n₀ ≥ 1, ∃ p ≥ 1, ∀ n ≥ n₀,
      ((repeatMatching A α C τ β B β' (n + p)).Solvable P ↔
        (repeatMatching A α C τ β B β' n).Solvable P) := by
  obtain ⟨M, hM⟩ := exists_coversCopies h.context hc
  obtain ⟨n₀, hn₀, p, hp, -, hper⟩ := period_le_of_coversCopies h hc hM
  exact ⟨n₀, hn₀, p, hp, hper⟩

end Matchings
end Contraction
