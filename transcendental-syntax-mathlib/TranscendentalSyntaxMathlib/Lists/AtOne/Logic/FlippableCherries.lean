import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.CherryGraphs
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.SplittingVertices

/-!
# The cherry lemma

The cherry lemma (`cherryLemma`, the statement `CherryLemma` of `CherryGraphs`): in a cherry graph
whose transversals are forests, with distinct centre and premises, if there is a cherry, some
cherry can be flipped. With it, `IsMixNet.proofLinking` in `MixNets` proves Fleury and Retoré's
theorem, which Paper III (Logic) at main 1bc4e5e9 cites in Section 5, the paragraph "Formulas and
proofs" (before Section 5.1), and uses for the clause of Lemma 5.3 (LOG-048) on mix nets; nothing
here is stated in the paper. The proof colours each edge by its cherry and applies Yeo's theorem
in the form of R. Di Guardia, O. Laurent, L. Tortora de Falco and L. Vaux Auclair (Yeo's theorem
for locally colored graphs: the path to sequentialization in linear logic, arXiv:2603.03262, 2026,
Theorem 3.6), proved in `SplittingVertices` (`Multigraph.exists_splitting`).

* **The multigraph of a cherry graph** (`CherryGraph.toMultigraph`, `CherryGraph.eraseCherry`):
  the two edges of each cherry, coloured by their cherry (`Prod.fst`); and the cherry graph
  without one of its cherries.
* **Forests and properly coloured cycles** (`CherryGraph.NoCycle.not_isProperCycle`,
  `CherryGraph.WellFormed.noCycle_of_forall_not_isProperCycle`,
  `CherryGraph.WellFormed.noCycle_iff`): the transversals are forests exactly when no cycle is
  properly coloured. A properly coloured cycle passes through at most one edge of each cherry, as
  the two edges of a cherry meet at its centre, so a transversal contains it; a cycle of a
  transversal is properly coloured, as its edges belong to distinct cherries.
* **Centres** (`CherryGraph.WellFormed.cuspPoint_iff`, `CherryGraph.not_joined_eraseCherry`): the
  cusp-points are the centres, each with its cherry; and once its cherry is removed, a splitting
  centre is not joined to the premise `false` of the cherry.
* **The cherry lemma** (`CherryGraph.exists_flippable_joined`, `cherryLemma`), by induction on
  the number of cherries: if the centre of some cherry is joined to `x`, so is the centre of a
  cherry that can be flipped. Yeo's theorem gives a cherry `r` joined to `x` whose centre is
  splitting. If `r` cannot be flipped, the induction applies to the cherry graph without `r`, from
  the premise `false` of `r`, and the splitting centre keeps the cherry it gives flippable in the
  whole graph. Taking the cherries joined to `x`, rather than a component, avoids restricting the
  graph.

General facts on multigraphs proved here: `Multigraph.IsWalk.mono`,
`Multigraph.joined_of_ends_eq`, `Multigraph.cusps_eq_zero_of_nodup`,
`Multigraph.IsCycle.cusps_ne_zero_or_baseCusp`.

Package declarations used: `Multigraph`, `Multigraph.Joins`, `Multigraph.Joined`,
`Multigraph.eraseEdge`, `Multigraph.Joined.symm`, `Multigraph.Joined.mono` (from `Multigraphs`);
`Multigraph.Acyclic`, `Multigraph.Acyclic.mono`, `Multigraph.Joined.map`,
`Multigraph.Joined.eraseEdge_or` (from `Forests`); `CherryGraph`, `CherryGraph.WellFormed`,
`CherryGraph.transversal`, `CherryGraph.NoCycle`, `CherryGraph.Flippable`, `CherryLemma` (from
`CherryGraphs`); `Multigraph.dartEnds`, `Multigraph.source`, `Multigraph.target`,
`Multigraph.opposite`, `Multigraph.source_opposite`, `Multigraph.target_opposite`,
`Multigraph.IsWalk`, `Multigraph.visits`, `Multigraph.IsPath`, `Multigraph.IsCycle`,
`Multigraph.isWalk_cons`, `Multigraph.isWalk_append`, `Multigraph.isWalk_append_singleton`,
`Multigraph.IsWalk.fst_mem`, `Multigraph.IsWalk.joined_of_joins`, `Multigraph.IsWalk.map`,
`Multigraph.IsWalk.exists_isPath`, `Multigraph.IsWalk.exists_cut`,
`Multigraph.Joined.exists_isWalk`, `Multigraph.IsCycle.eq_of_source_eq`,
`Multigraph.IsCycle.eq_of_target_eq`, `Multigraph.BaseCusp`, `Multigraph.baseCusp_iff`,
`Multigraph.cusps`, `Multigraph.cusps_cons_cons`, `Multigraph.cusps_append_cons_cons` (from
`Walks`); `Multigraph.Splitting`, `Multigraph.Splitting.mem_visits`, `Multigraph.CuspPoint`,
`Multigraph.IsProperCycle`, `Multigraph.exists_splitting` (from `SplittingVertices`). No core
declarations are used.
-/

namespace Contraction.AtOne

universe u v w

namespace Multigraph

variable {V : Type u} {E : Type v} {Q : Type w}

/-- **Walks stay walks with more edges**, in a multigraph with the same ends on the edges of the
walk. -/
theorem IsWalk.mono {G H : Multigraph V E} (hE : G.edges ⊆ H.edges)
    (hends : ∀ e ∈ G.edges, H.ends e = G.ends e) {x y : V} {l : List (E × Bool)}
    (h : G.IsWalk x l y) : H.IsWalk x l y := by
  have hst : ∀ d : E × Bool, d.1 ∈ G.edges →
      H.source d = G.source d ∧ H.target d = G.target d := by
    rintro ⟨e, b⟩ he
    have := hends e he
    cases b <;> simp [source, target, dartEnds, this]
  induction l generalizing x with
  | nil => exact h
  | cons d l ih =>
    obtain ⟨hd, hsd, h⟩ := h
    exact ⟨hE hd, (hst d hd).1.trans hsd, by rw [(hst d hd).2]; exact ih h⟩

/-- **An edge with the ends of a dart joins them**, in any multigraph. -/
theorem joined_of_ends_eq {E' : Type*} {G : Multigraph V E} {H : Multigraph V E'}
    {d : E × Bool} {f : E'} (hf : f ∈ H.edges) (hends : H.ends f = G.ends d.1) :
    H.Joined (G.source d) (G.target d) := by
  obtain ⟨e, b⟩ := d
  refine Relation.ReflTransGen.single ⟨f, hf, ?_⟩
  cases b
  · exact Or.inr hends
  · exact Or.inl hends

/-- **No cusp where the colours are distinct**: darts whose edges have distinct colours make no
cusp. -/
theorem cusps_eq_zero_of_nodup [DecidableEq Q] (c : E → Q) :
    ∀ {l : List (E × Bool)}, (l.map fun d => c d.1).Nodup → cusps c l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | d :: d' :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have hne : c d.1 ≠ c d'.1 := fun he =>
      h.1 (List.mem_map.2 ⟨d', List.mem_cons_self .., he.symm⟩)
    simp only [cusps_cons_cons, hne, ↓reduceIte, Nat.zero_add]
    exact cusps_eq_zero_of_nodup c h.2

/-- **A cusp where one dart ends and another starts**: in a cycle, two darts of one colour, the
first ending where the second starts, make a cusp, inside the cycle or at its base. -/
theorem IsCycle.cusps_ne_zero_or_baseCusp [DecidableEq Q] (c : E → Q) {G : Multigraph V E}
    {x : V} {l : List (E × Bool)} (h : G.IsCycle x l) {d d' : E × Bool} (hd : d ∈ l)
    (hd' : d' ∈ l) (hdd : G.target d = G.source d') (hc : c d.1 = c d'.1) :
    cusps c l ≠ 0 ∨ BaseCusp c l := by
  obtain ⟨s, r, rfl⟩ := List.append_of_mem hd
  rcases r with _ | ⟨e, r⟩
  · -- `d` is the last dart, so `d'` is the first
    right
    obtain ⟨k, rest, hkr⟩ := List.exists_cons_of_ne_nil (show s ++ [d] ≠ [] by simp)
    have hk : k ∈ s ++ [d] := by
      rw [hkr]
      exact List.mem_cons_self ..
    have hsk : G.source k = x := by
      have hw := h.1
      rw [hkr] at hw
      exact hw.2.1
    have htd : G.target d = x := (isWalk_append_singleton.1 h.1).2.2
    have hkd' : k = d' := h.eq_of_source_eq hk hd' (hsk.trans (htd.symm.trans hdd))
    have hhead : (s ++ [d]).head? = some k := by simp only [hkr, List.head?_cons]
    have hlast : (s ++ [d]).getLast? = some d := by simp
    rw [baseCusp_iff c hhead hlast, hkd']
    exact hc.symm
  · -- the dart after `d` is `d'`
    left
    have hse : G.source e = G.target d := by
      obtain ⟨y, -, h₂⟩ := isWalk_append.1 h.1
      exact h₂.2.2.2.1
    have hed' : e = d' := h.eq_of_source_eq (by simp) hd' (hse.trans hdd)
    rw [cusps_append_cons_cons, hed']
    have h1 : (if c d.1 = c d'.1 then 1 else 0) = 1 := by simp [hc]
    omega

end Multigraph

namespace CherryGraph

variable {V : Type u} {Q : Type w} [DecidableEq Q]

/-- **The multigraph of a cherry graph**: its vertices, and the two edges of each cherry; the edge
`(q, b)` joins the centre of `q` to its premise `b`. Coloured by their cherries (`Prod.fst`), two
consecutive edges of a path have one colour when the path passes through both edges of a cherry. -/
def toMultigraph (G : CherryGraph V Q) : Multigraph V (Q × Bool) :=
  ⟨G.verts, (G.cherries.image fun q => (q, false)) ∪ G.cherries.image fun q => (q, true),
    fun e => (G.centre e.1, G.premise e.1 e.2)⟩

theorem mem_toMultigraph_edges {G : CherryGraph V Q} {e : Q × Bool} :
    e ∈ G.toMultigraph.edges ↔ e.1 ∈ G.cherries := by
  obtain ⟨q, b⟩ := e
  cases b <;> simp [toMultigraph]

/-- **The cusp-points of a cherry graph** are its centres, each with its cherry. -/
theorem WellFormed.cuspPoint_iff {G : CherryGraph V Q} (hG : G.WellFormed) {z : V} {β : Q} :
    G.toMultigraph.CuspPoint Prod.fst z β ↔ β ∈ G.cherries ∧ G.centre β = z := by
  constructor
  · rintro ⟨⟨q₁, b₁⟩, he₁, ⟨q₂, b₂⟩, -, hne, hc₁, hc₂, h₁, h₂⟩
    change q₁ = β at hc₁
    change q₂ = β at hc₂
    have hq₁ : q₁ ∈ G.cherries := mem_toMultigraph_edges.1 he₁
    rw [← hc₁]
    refine ⟨hq₁, ?_⟩
    by_contra hz
    change G.centre q₁ = z ∨ G.premise q₁ b₁ = z at h₁
    change G.centre q₂ = z ∨ G.premise q₂ b₂ = z at h₂
    rw [hc₂, ← hc₁] at h₂ hne
    have hp₁ : G.premise q₁ b₁ = z := h₁.resolve_left hz
    have hp₂ : G.premise q₁ b₂ = z := h₂.resolve_left hz
    have hb : b₁ ≠ b₂ := fun h => hne (by rw [h])
    apply hG.premise_ne q₁ hq₁
    cases b₁ <;> cases b₂
    · exact absurd rfl hb
    · exact hp₁.trans hp₂.symm
    · exact hp₂.trans hp₁.symm
    · exact absurd rfl hb
  · rintro ⟨hq, rfl⟩
    exact ⟨(β, false), mem_toMultigraph_edges.2 hq, (β, true), mem_toMultigraph_edges.2 hq,
      by simp, rfl, rfl, Or.inl rfl, Or.inl rfl⟩

/-- **`G` without the cherry `r`.** -/
def eraseCherry (G : CherryGraph V Q) (r : Q) : CherryGraph V Q :=
  { G with cherries := G.cherries.erase r }

theorem mem_eraseCherry {G : CherryGraph V Q} {r q : Q} :
    q ∈ (G.eraseCherry r).cherries ↔ q ≠ r ∧ q ∈ G.cherries :=
  show q ∈ G.cherries.erase r ↔ _ from Finset.mem_erase

theorem mem_eraseCherry_toMultigraph_edges {G : CherryGraph V Q} {r : Q} {e : Q × Bool} :
    e ∈ (G.eraseCherry r).toMultigraph.edges ↔ e.1 ≠ r ∧ e.1 ∈ G.cherries :=
  mem_toMultigraph_edges.trans mem_eraseCherry

theorem eraseCherry_toMultigraph_edges_subset (G : CherryGraph V Q) (r : Q) :
    (G.eraseCherry r).toMultigraph.edges ⊆ G.toMultigraph.edges :=
  fun _ he => mem_toMultigraph_edges.2 (mem_eraseCherry_toMultigraph_edges.1 he).2

theorem WellFormed.eraseCherry {G : CherryGraph V Q} (hG : G.WellFormed) (r : Q) :
    (G.eraseCherry r).WellFormed where
  centre_mem q hq := hG.centre_mem q (Finset.mem_of_mem_erase hq)
  premise_mem q hq := hG.premise_mem q (Finset.mem_of_mem_erase hq)
  centre_ne q hq := hG.centre_ne q (Finset.mem_of_mem_erase hq)
  premise_ne q hq := hG.premise_ne q (Finset.mem_of_mem_erase hq)

theorem NoCycle.eraseCherry {G : CherryGraph V Q} (hH : G.NoCycle) (r : Q) :
    (G.eraseCherry r).NoCycle :=
  fun t => (hH t).mono (Finset.erase_subset r G.cherries) fun _ _ => rfl

/-- **Forests of transversals leave no properly coloured cycle**: if every transversal of the
cherries is a forest, no cycle of `G.toMultigraph` is properly coloured, with one colour for each
cherry. Such a cycle passes through at most one edge of each cherry, as the two edges of a cherry
meet at its centre, so a transversal contains it. -/
theorem NoCycle.not_isProperCycle {G : CherryGraph V Q} (hH : G.NoCycle) (z : V)
    (l : List ((Q × Bool) × Bool)) : ¬ G.toMultigraph.IsProperCycle Prod.fst z l := by
  rintro ⟨hl, hc, hb⟩
  -- two darts of `l` of one cherry are equal
  have hone : ∀ d ∈ l, ∀ d' ∈ l, d.1.1 = d'.1.1 → d = d' := by
    intro d hd d' hd' hdd'
    by_contra hne
    have key : ∀ e ∈ l, ∀ e' ∈ l, e.1.1 = e'.1.1 →
        G.toMultigraph.target e = G.toMultigraph.source e' → False := by
      intro e he e' he' hee' htt
      rcases Multigraph.IsCycle.cusps_ne_zero_or_baseCusp Prod.fst hl he he' htt hee' with h | h
      · exact h hc
      · exact hb h
    obtain ⟨⟨q, b⟩, s⟩ := d
    obtain ⟨⟨q', b'⟩, s'⟩ := d'
    obtain rfl : q = q' := hdd'
    cases s <;> cases s'
    · exact hne (hl.eq_of_target_eq hd hd' rfl)
    · exact key _ hd _ hd' rfl rfl
    · exact key _ hd' _ hd rfl rfl
    · exact hne (hl.eq_of_source_eq hd hd' rfl)
  -- the transversal through the edges of `l`
  obtain ⟨t, ht⟩ : ∃ t : Q → Bool, ∀ d ∈ l, t d.1.1 = d.1.2 := by
    refine ⟨fun q => decide (∃ d ∈ l, d.1 = (q, true)), ?_⟩
    rintro ⟨⟨q, b⟩, s⟩ hd
    cases b
    · show decide _ = false
      rw [decide_eq_false_iff_not]
      rintro ⟨d', hd', hd'e⟩
      have hdd' := hone _ hd _ hd' (congrArg Prod.fst hd'e).symm
      rw [← hdd'] at hd'e
      simp at hd'e
    · show decide _ = true
      rw [decide_eq_true_eq]
      exact ⟨_, hd, rfl⟩
  obtain ⟨d₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hl.2.1
  have hd₀ : d₀ ∈ d₀ :: rest := List.mem_cons_self ..
  have he₀ : d₀.1.1 ∈ G.cherries := mem_toMultigraph_edges.1 hl.1.1
  have hrest : ∀ d ∈ rest, d.1.1 ≠ d₀.1.1 := by
    intro d hd hdd
    have hnd := hl.2.2.2
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [hone d (List.mem_cons_of_mem _ hd) d₀ hd₀ hdd] at hd
    exact hnd.1 (List.mem_map.2 ⟨d₀, hd, rfl⟩)
  -- the other darts of `l` lie in the transversal `t` without the edge of `d₀`
  have hT : ∀ d ∈ rest, ((G.transversal G.cherries t).eraseEdge d₀.1.1).Joined
      (G.toMultigraph.source d) (G.toMultigraph.target d) := by
    intro d hd
    have hdc : d.1.1 ∈ G.cherries := mem_toMultigraph_edges.1 (hl.1.2.2.fst_mem hd)
    refine Multigraph.joined_of_ends_eq
      (show d.1.1 ∈ G.cherries.erase d₀.1.1 from Finset.mem_erase.2 ⟨hrest d hd, hdc⟩) ?_
    show (G.centre d.1.1, G.premise d.1.1 (t d.1.1)) = (G.centre d.1.1, G.premise d.1.1 d.1.2)
    rw [ht d (List.mem_cons_of_mem _ hd)]
  have hj := hl.1.2.2.joined_of_joins hT
  have hz : G.toMultigraph.source d₀ = z := hl.1.2.1
  rw [← hz] at hj
  have htd₀ := ht d₀ hd₀
  refine hH t d₀.1.1 he₀ ?_
  obtain ⟨⟨q₀, b₀⟩, s₀⟩ := d₀
  change t q₀ = b₀ at htd₀
  show ((G.transversal G.cherries t).eraseEdge q₀).Joined (G.centre q₀) (G.premise q₀ (t q₀))
  rw [htd₀]
  cases s₀
  · exact hj
  · exact hj.symm

/-- **Without a properly coloured cycle, the transversals are forests**: with the centre and the
premises of each cherry distinct, a cycle of a transversal is a properly coloured cycle of
`G.toMultigraph`, with one edge of each of its cherries. -/
theorem WellFormed.noCycle_of_forall_not_isProperCycle {G : CherryGraph V Q} (hG : G.WellFormed)
    (h : ∀ z l, ¬ G.toMultigraph.IsProperCycle Prod.fst z l) : G.NoCycle := by
  intro t e he hj
  obtain ⟨p₀, hp₀⟩ := hj.exists_isWalk
  obtain ⟨p, hp, -⟩ := hp₀.exists_isPath
  have hpe : ∀ d ∈ p, d.1 ≠ e ∧ d.1 ∈ G.cherries :=
    fun d hd => Finset.mem_erase.1 (hp.1.fst_mem hd)
  obtain ⟨hw, -⟩ := Multigraph.IsWalk.map (H := G.toMultigraph) (fun q => (q, t q))
    (fun q hq => ⟨mem_toMultigraph_edges.2 (Finset.mem_of_mem_erase hq), rfl⟩) hp.1
  have hne : G.centre e ≠ G.premise e (t e) := hG.centre_ne e he (t e)
  obtain ⟨k, p', rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by
    rintro rfl
    exact hne hp.1)
  have htgt : ∀ d : Q × Bool, G.toMultigraph.target ((d.1, t d.1), d.2) =
      ((G.transversal G.cherries t).eraseEdge e).target d := by
    rintro ⟨q, b⟩
    cases b <;> rfl
  have hcol : (((k :: p').map (fun d => ((d.1, t d.1), d.2)) ++ [((e, t e), false)]).map
      fun d => d.1.1).Nodup := by
    have hmap : (((k :: p').map (fun d => ((d.1, t d.1), d.2)) ++ [((e, t e), false)]).map
        fun d => d.1.1) = (k :: p').map Prod.fst ++ [e] := by
      simp [Function.comp_def]
    rw [hmap, List.nodup_append]
    refine ⟨hp.2.2, List.nodup_singleton e, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    rw [hb]
    exact (hpe d hd).1
  refine h (G.centre e) ((k :: p').map (fun d => ((d.1, t d.1), d.2)) ++ [((e, t e), false)])
    ⟨⟨Multigraph.isWalk_append_singleton.2 ⟨hw, mem_toMultigraph_edges.2 he, rfl⟩, by simp, ?_,
      ?_⟩, Multigraph.cusps_eq_zero_of_nodup Prod.fst hcol, ?_⟩
  · rw [List.map_append, List.map_map,
      show (G.toMultigraph.target ∘ fun d : Q × Bool => ((d.1, t d.1), d.2)) =
        ((G.transversal G.cherries t).eraseEdge e).target from funext htgt,
      List.nodup_append_comm]
    exact hp.2.1
  · refine List.Nodup.of_map Prod.fst ?_
    rw [List.map_map]
    exact hcol
  · have hhead : ((k :: p').map (fun d => ((d.1, t d.1), d.2)) ++ [((e, t e), false)]).head? =
        some ((k.1, t k.1), k.2) := by simp
    have hlast : ((k :: p').map (fun d => ((d.1, t d.1), d.2)) ++
        [((e, t e), false)]).getLast? = some ((e, t e), false) :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    rw [Multigraph.baseCusp_iff Prod.fst hhead hlast]
    exact (hpe k (List.mem_cons_self ..)).1

/-- **Forests of transversals and properly coloured cycles**: with distinct centre and premises,
the transversals of a cherry graph are forests exactly when no cycle of `G.toMultigraph` is
properly coloured, with one colour for each cherry. -/
theorem WellFormed.noCycle_iff {G : CherryGraph V Q} (hG : G.WellFormed) :
    G.NoCycle ↔ ∀ z l, ¬ G.toMultigraph.IsProperCycle Prod.fst z l :=
  ⟨fun hH => hH.not_isProperCycle, hG.noCycle_of_forall_not_isProperCycle⟩

/-- **A splitting centre is cut off from the premises of its cherry** once the cherry is removed:
if the centre of `r` is splitting, no path of `G` without `r` joins it to the premise `false` of
`r`. A path that did, stopped at its first visit to the centre, would join the ends of two darts
from the centre of different colours, the edge `false` of `r` and the last edge of the path,
without passing through the centre. -/
theorem not_joined_eraseCherry {G : CherryGraph V Q} (hG : G.WellFormed) {r : Q}
    (hr : r ∈ G.cherries) (hz : G.toMultigraph.Splitting Prod.fst (G.centre r)) :
    ¬ (G.eraseCherry r).toMultigraph.Joined (G.premise r false) (G.centre r) := by
  intro hj
  obtain ⟨l, hl⟩ := hj.exists_isWalk
  have hne : G.premise r false ≠ G.centre r := (hG.centre_ne r hr false).symm
  have hl0 : l ≠ [] := by
    rintro rfl
    exact hne hl
  obtain ⟨s, e, rest, rfl, he, hs⟩ := hl.exists_cut hl0 (· = G.centre r) rfl
  have he₁ : e.1 ∈ (G.eraseCherry r).toMultigraph.edges :=
    hl.fst_mem (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨her, heG⟩ := mem_eraseCherry_toMultigraph_edges.1 he₁
  have hsw : G.toMultigraph.IsWalk (G.premise r false) s
      (G.toMultigraph.target (Multigraph.opposite e)) := by
    rw [Multigraph.target_opposite]
    obtain ⟨y, h₁, h₂⟩ := Multigraph.isWalk_append.1 hl
    obtain ⟨-, hy, -⟩ := Multigraph.isWalk_cons.1 h₂
    rw [show G.toMultigraph.source e = y from hy]
    exact h₁.mono (eraseCherry_toMultigraph_edges_subset G r) fun _ _ => rfl
  have hmem := hz.mem_visits Prod.fst (d₁ := ((r, false), true)) (d₂ := Multigraph.opposite e)
    (mem_toMultigraph_edges.2 hr) (mem_toMultigraph_edges.2 heG) rfl
    (by rw [Multigraph.source_opposite]; exact he) (fun h => her h.symm) hsw
  rcases List.mem_cons.1 hmem with h | h
  · exact hne h.symm
  · exact hs _ h rfl

/-- **A cherry that can be flipped, joined to `x`**: in a cherry graph with distinct centre and
premises whose transversals are forests, if the centre of some cherry is joined to `x`, the centre
of some cherry that can be flipped is joined to `x`. By induction on the number of cherries:
Yeo's theorem (`Multigraph.exists_splitting`) gives a cherry `r` joined to `x` whose centre is
splitting. Either `r` can be flipped, or a transversal of the other cherries joins its premises,
and the induction on `G` without `r` gives a cherry `q`, joined to the premise `false` of `r`,
that can be flipped without `r`. A transversal of the other cherries that joined the premises of
`q` through an edge of `r` would join the centre of `r` to its premise `false` without `r`, against
splitting. -/
theorem exists_flippable_joined (n : ℕ) : ∀ (G : CherryGraph V Q), G.cherries.card ≤ n →
    G.WellFormed → G.NoCycle → ∀ (x : V) (q₀ : Q), q₀ ∈ G.cherries →
    G.toMultigraph.Joined x (G.centre q₀) →
    ∃ q ∈ G.cherries, G.toMultigraph.Joined x (G.centre q) ∧ G.Flippable q := by
  induction n with
  | zero =>
    intro G hn _ _ x q₀ hq₀ _
    rw [Nat.le_zero, Finset.card_eq_zero] at hn
    rw [hn] at hq₀
    simp at hq₀
  | succ n ih =>
    intro G hn hG hH x q₀ hq₀ hxq₀
    -- a cherry joined to `x` with a splitting centre
    obtain ⟨z, r, hcp, hxz, hz⟩ := Multigraph.exists_splitting Prod.fst hH.not_isProperCycle
      ⟨G.centre q₀, q₀, hG.cuspPoint_iff.2 ⟨hq₀, rfl⟩, hxq₀⟩
    obtain ⟨hr, rfl⟩ := hG.cuspPoint_iff.1 hcp
    by_cases hrf : G.Flippable r
    · exact ⟨r, hr, hxz, hrf⟩
    -- a transversal of the other cherries joins the premises of `r`
    obtain ⟨t, ht⟩ : ∃ t, (G.transversal (G.cherries.erase r) t).Joined (G.premise r false)
        (G.premise r true) := by
      by_contra h
      exact hrf fun t ht => h ⟨t, ht⟩
    have hcard : (G.eraseCherry r).cherries.card ≤ n := by
      show (G.cherries.erase r).card ≤ n
      rw [Finset.card_erase_of_mem hr]
      omega
    have hnot := not_joined_eraseCherry hG hr hz
    -- some cherry without `r` has its centre joined to the premise `false` of `r`
    obtain ⟨q₁, hq₁, hj₁⟩ : ∃ q ∈ (G.eraseCherry r).cherries,
        (G.eraseCherry r).toMultigraph.Joined (G.premise r false)
          ((G.eraseCherry r).centre q) := by
      rcases Relation.ReflTransGen.cases_head ht with h | ⟨w, ⟨q₁, hq₁, hends⟩, -⟩
      · exact absurd h (hG.premise_ne r hr)
      · refine ⟨q₁, hq₁, ?_⟩
        rcases hends with h | h
        · have h' : G.centre q₁ = G.premise r false := congrArg Prod.fst h
          rw [← h']
          exact .refl
        · have h' : G.premise q₁ (t q₁) = G.premise r false := congrArg Prod.snd h
          rw [← h']
          exact Relation.ReflTransGen.single
            ⟨(q₁, t q₁), mem_toMultigraph_edges.2 hq₁, Or.inr rfl⟩
    obtain ⟨q, hq, hjq, hqf⟩ := ih (G.eraseCherry r) hcard (hG.eraseCherry r)
      (hH.eraseCherry r) (G.premise r false) q₁ hq₁ hj₁
    have hqG : q ∈ G.cherries := (mem_eraseCherry.1 hq).2
    have hsub : ∀ a b, (G.eraseCherry r).toMultigraph.Joined a b →
        G.toMultigraph.Joined a b :=
      fun a b h => h.mono _ (eraseCherry_toMultigraph_edges_subset G r) fun _ _ => rfl
    refine ⟨q, hqG, ?_, fun t₂ ht₂ => ?_⟩
    · have hr₁ : G.toMultigraph.Joined (G.centre r) (G.premise r false) :=
        Relation.ReflTransGen.single ⟨(r, false), mem_toMultigraph_edges.2 hr, Or.inl rfl⟩
      exact hxz.trans (hr₁.trans (hsub _ _ hjq))
    · have hjb : ∀ b, (G.eraseCherry r).toMultigraph.Joined (G.premise r false)
          (G.premise q b) :=
        fun b => hjq.trans (Relation.ReflTransGen.single
          ⟨(q, b), mem_toMultigraph_edges.2 hq, Or.inl rfl⟩)
      have htr : ∀ a b, ((G.transversal (G.cherries.erase q) t₂).eraseEdge r).Joined a b →
          (G.eraseCherry r).toMultigraph.Joined a b := by
        intro a b h
        refine Multigraph.Joined.map id (fun e he => ?_) h
        have he' := Finset.mem_erase.1 (show e ∈ (G.cherries.erase q).erase r from he)
        exact Relation.ReflTransGen.single ⟨(e, t₂ e), mem_toMultigraph_edges.2
          (mem_eraseCherry.2 ⟨he'.1, Finset.mem_of_mem_erase he'.2⟩), Or.inl rfl⟩
      rcases Multigraph.Joined.eraseEdge_or r ht₂ with h | ⟨h₁, -⟩ | ⟨-, h₂⟩
      · refine hqf t₂ (h.mono _ (fun e he => ?_) fun _ _ => rfl)
        obtain ⟨her, heq⟩ := Finset.mem_erase.1 (show e ∈ (G.cherries.erase q).erase r from he)
        obtain ⟨heq', hec⟩ := Finset.mem_erase.1 heq
        exact show e ∈ (G.cherries.erase r).erase q from
          Finset.mem_erase.2 ⟨heq', Finset.mem_erase.2 ⟨her, hec⟩⟩
      · exact hnot ((hjb false).trans (htr _ _ h₁))
      · exact hnot ((hjb true).trans (htr _ _ h₂).symm)

end CherryGraph

/-- **The cherry lemma**: in a cherry graph whose transversals are forests, with distinct centre
and premises, if there is a cherry, some cherry can be flipped. It is the step of Fleury and
Retoré's theorem (`IsMixNet.proofLinking` in `MixNets`) that makes a par into a tensor; Paper III
(Logic) at main 1bc4e5e9 cites the theorem in Section 5, the paragraph "Formulas and proofs", and
uses it for the clause of Lemma 5.3 (LOG-048) on mix nets. -/
theorem cherryLemma : CherryLemma.{u, w} := by
  intro V Q _ G hG hH hne
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨q, hq, -, hqf⟩ := CherryGraph.exists_flippable_joined G.cherries.card G le_rfl hG hH
    (G.centre q₀) q₀ hq₀ .refl
  exact ⟨q, hq, hqf⟩

end Contraction.AtOne
