import TranscendentalSyntaxMathlib.Graphs.Walks

/-!
# A splitting vertex where no cycle is properly coloured

Yeo's theorem for a colouring of the edges of a multigraph, in the form of R. Di Guardia,
O. Laurent, L. Tortora de Falco and L. Vaux Auclair, "Yeo's theorem for locally colored graphs:
the path to sequentialization in linear logic" (arXiv:2603.03262, 2026), cited as DGLV. This module
prepares a proof of the cherry lemma (`CherryLemma` in `CherryGraphs`), and so of Fleury and
Retoré's theorem (`IsMixNet.proofLinking` in `MixNets`), which Paper III (Logic) at main 1bc4e5e9
cites in Section 5, the paragraph "Formulas and proofs" (before Section 5.1), and uses for the
clause of Lemma 5.3 (LOG-048) on mix nets. The paper states nothing proved here.

Everything is stated for any multigraph and any colouring `c` of its edges: loops and parallel
edges are allowed, and no hypothesis asks for them to be absent.

* **Cusp-points, splitting vertices and properly coloured cycles** (`Multigraph.CuspPoint`,
  `Multigraph.Splitting`, `Multigraph.IsProperCycle`; DGLV pp. 6-7): `(u, β)` is a cusp-point
  when two different edges of colour `β` have `u` as an end; `z` is splitting when every cycle with
  base `z` has a cusp at `z`; a cycle is properly coloured when it has no cusp at all. If `z` is
  splitting, every walk between the ends of two darts from `z` of different colours passes
  through `z` (`Multigraph.Splitting.mem_visits`; DGLV p. 12).
* **Cusp minimization** (`Multigraph.cusp_minimization_after_cusp`,
  `Multigraph.cusp_minimization`; DGLV Lemma 2.5): a path without a cusp from a cusp of a cycle
  `ω` with no cusp at its base, starting with an edge of another colour and meeting `ω` only at
  its ends, gives a properly coloured cycle or a cycle with the same base, no cusp there, and
  fewer cusps. Hence, when no cycle is properly coloured, such a path from a cusp of a cycle with
  the fewest cusps does not end on that cycle (`Multigraph.not_mem_visits_of_fewest_cusps`;
  DGLV Corollary 2.7), and such a cycle exists (`Multigraph.exists_fewest_cusps`).
* **The order** (`Multigraph.Reaches`, `Multigraph.Precedes`, `Multigraph.Reaches.prefix`,
  `Multigraph.reaches_append`, `Multigraph.not_precedes_self`, `Multigraph.Precedes.trans`;
  DGLV Definition 3.1, Remark 3.2, Lemmas 3.3 and 3.4): `(x, α) ◁ (y, β)` is irreflexive and
  transitive.
* **DGLV Proposition 3.5** (`Multigraph.exists_precedes`): when no cycle is properly coloured, a
  vertex that is not splitting has a cusp-point above it.
* **A splitting vertex** (`Multigraph.exists_splitting`; DGLV Theorem 3.6, with the cusp-points
  joined to a vertex `x` for its parameter `P`): when no cycle is properly coloured and some
  cusp-point is joined to `x`, some cusp-point `(z, β)` joined to `x` has `z` splitting. A
  maximal cusp-point for `◁` exists because they are finitely many.

Package declarations used: `Multigraph`, `Multigraph.Joined` (from `Multigraphs`);
`Multigraph.source`, `Multigraph.target`, `Multigraph.opposite`, `Multigraph.reverseDarts`,
`Multigraph.IsWalk`, `Multigraph.visits`, `Multigraph.IsPath`, `Multigraph.IsCycle`,
`Multigraph.BaseCusp`, `Multigraph.cusps`, `Multigraph.IsWalk.exists_isPath`,
`Multigraph.IsWalk.exists_cut`, `Multigraph.IsPath.append`, `Multigraph.IsPath.append_isCycle`,
`Multigraph.exists_first_cusp` (from `Walks`). No core declarations are used.
-/

namespace TranscendentalSyntax.Graphs

universe u v w

namespace Multigraph

variable {V : Type u} {E : Type v} {Q : Type w} {G : Multigraph V E}

/-! ## Lists, darts and paths -/

private theorem exists_head?_eq_some {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ a, l.head? = some a := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact ⟨a, rfl⟩

private theorem exists_getLast?_eq_some {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ a, l.getLast? = some a := by
  rcases List.eq_nil_or_concat l with h' | ⟨L, b, rfl⟩
  · exact absurd h' h
  · exact ⟨b, by simp⟩

private theorem head?_append_singleton {α : Type*} (s : List α) (d : α) (t : List α) :
    (s ++ [d]).head? = (s ++ d :: t).head? := by
  cases s <;> rfl

theorem source_mem_ends (d : E × Bool) :
    (G.ends d.1).1 = G.source d ∨ (G.ends d.1).2 = G.source d := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem target_mem_ends (d : E × Bool) :
    (G.ends d.1).1 = G.target d ∨ (G.ends d.1).2 = G.target d := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem IsWalk.visits_reverseDarts {x y : V} {l : List (E × Bool)} (h : G.IsWalk x l y) :
    G.visits y (reverseDarts l) = (G.visits x l).reverse := by
  rw [h.visits_eq, visits, map_target_reverseDarts]
  simp

/-- A cycle and its reverse visit the same vertices. -/
theorem IsCycle.mem_visits_reverseDarts {x v : V} {l : List (E × Bool)} (h : G.IsCycle x l) :
    v ∈ G.visits x (reverseDarts l) ↔ v ∈ G.visits x l := by
  rw [h.1.visits_reverseDarts, List.mem_reverse]

theorem IsPath.nodup_source {x y : V} {l : List (E × Bool)} (h : G.IsPath x l y) :
    (l.map G.source).Nodup := by
  have hv := h.2.1
  rw [h.1.visits_eq] at hv
  exact hv.of_append_left

/-- **One dart of a path starts at each vertex.** -/
theorem IsPath.eq_of_source_eq {x y : V} {l : List (E × Bool)} (h : G.IsPath x l y)
    {d d' : E × Bool} (hd : d ∈ l) (hd' : d' ∈ l) (he : G.source d = G.source d') : d = d' :=
  List.inj_on_of_nodup_map h.nodup_source hd hd' he

/-- **No dart of a path is a loop.** -/
theorem IsPath.source_ne_target {x y : V} {l : List (E × Bool)} (h : G.IsPath x l y)
    {d : E × Bool} (hd : d ∈ l) : G.source d ≠ G.target d := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hd
  obtain ⟨z, h₁, h₂⟩ := isWalk_append.1 h.1
  obtain ⟨-, hz, -⟩ := isWalk_cons.1 h₂
  have hv := h.2.1
  rw [visits_append, List.nodup_append] at hv
  exact hv.2.2 (G.source d) (by rw [hz]; exact h₁.mem_visits) (G.target d)
    (List.mem_map_of_mem (List.mem_cons_self ..))

/-- The part of a walk up to a dart is a walk to the end of that dart. -/
theorem IsWalk.prefix_cons {x y : V} {s t : List (E × Bool)} {d : E × Bool}
    (h : G.IsWalk x (s ++ d :: t) y) : G.IsWalk x (s ++ [d]) (G.target d) := by
  obtain ⟨z, h₁, h₂⟩ := isWalk_append.1 h
  obtain ⟨hd, hz, -⟩ := isWalk_cons.1 h₂
  exact isWalk_append_singleton.2 ⟨hz ▸ h₁, hd, rfl⟩

section Coloured

variable (c : E → Q)

/-- A cusp at the base depends only on the first and the last dart. -/
theorem baseCusp_congr {l l' : List (E × Bool)} (h₁ : l.head? = l'.head?)
    (h₂ : l.getLast? = l'.getLast?) : BaseCusp c l ↔ BaseCusp c l' := by
  unfold BaseCusp
  rw [h₁, h₂]

/-- **Cusps around a junction**: the cusps of `s ++ t` are those of `s`, those of `t`, and one
more where the last dart of `s` and the first dart of `t` have edges of one colour. -/
theorem cusps_append_eq [DecidableEq Q] {s t : List (E × Bool)} {a b : E × Bool}
    (hs : s.getLast? = some a) (ht : t.head? = some b) :
    cusps c (s ++ t) = cusps c s + (if c a.1 = c b.1 then 1 else 0) + cusps c t := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 hs
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 ht
  rw [List.append_assoc, List.singleton_append, cusps_append_cons_cons]

/-! ## Splitting vertices, cusp-points and properly coloured cycles -/

variable (G) in
/-- **A splitting vertex** (DGLV, p. 7): every cycle with base `z` has a cusp at `z`. -/
def Splitting (z : V) : Prop :=
  ∀ l, G.IsCycle z l → BaseCusp c l

variable (G) in
/-- **A cusp-point** `(u, β)` (DGLV, p. 6): two different edges of `G` of colour `β` have `u` as an
end. -/
def CuspPoint (u : V) (β : Q) : Prop :=
  ∃ e₁ ∈ G.edges, ∃ e₂ ∈ G.edges, e₁ ≠ e₂ ∧ c e₁ = β ∧ c e₂ = β ∧
    ((G.ends e₁).1 = u ∨ (G.ends e₁).2 = u) ∧ ((G.ends e₂).1 = u ∨ (G.ends e₂).2 = u)

/-- **Splitting in plain words** (DGLV, p. 12): if `z` is splitting, two darts from `z` of different
colours end at vertices that every walk between them joins through `z`. -/
theorem Splitting.mem_visits {z : V} (hz : G.Splitting c z) {d₁ d₂ : E × Bool}
    (h₁ : d₁.1 ∈ G.edges) (h₂ : d₂.1 ∈ G.edges) (hs₁ : G.source d₁ = z)
    (hs₂ : G.source d₂ = z) (hc : c d₁.1 ≠ c d₂.1) {l : List (E × Bool)}
    (hl : G.IsWalk (G.target d₁) l (G.target d₂)) : z ∈ G.visits (G.target d₁) l := by
  by_contra hzl
  obtain ⟨l', hl', hsub⟩ := hl.exists_isPath
  have hzl' : z ∉ G.visits (G.target d₁) l' := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hzl (by rw [h]; exact List.mem_cons_self ..)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact hzl (target_mem_visits _ (hsub hd))
  have hnot : ∀ d, G.source d = z → d.1 ∉ l'.map Prod.fst := by
    intro d hsd hd
    obtain ⟨e, he, hed⟩ := List.mem_map.1 hd
    rcases ends_of_fst_eq (G := G) hed with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hzl' (by rw [← hsd, ← h1]; exact hl'.1.source_mem_visits he)
    · exact hzl' (by rw [← hsd, ← h2]; exact target_mem_visits _ he)
  -- the cycle `d₁`, then `l'`, then `d₂` backwards, with base `z`
  have hcyc : G.IsCycle z (d₁ :: (l' ++ [opposite d₂])) := by
    refine ⟨⟨h₁, hs₁, isWalk_append.2 ⟨G.target d₂, hl'.1, ?_⟩⟩, List.cons_ne_nil _ _, ?_, ?_⟩
    · exact isWalk_singleton.2 ⟨h₂, source_opposite d₂, (target_opposite d₂).trans hs₂⟩
    · have : (d₁ :: (l' ++ [opposite d₂])).map G.target = G.visits (G.target d₁) l' ++ [z] := by
        simp [visits, hs₂]
      rw [this, List.nodup_append]
      refine ⟨hl'.2.1, List.nodup_singleton z, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      exact hzl' (by rw [← hb, ← hab]; exact ha)
    · have : (d₁ :: (l' ++ [opposite d₂])).map Prod.fst =
          d₁.1 :: (l'.map Prod.fst ++ [d₂.1]) := by
        simp
      rw [this, List.nodup_cons, List.nodup_append]
      refine ⟨fun h => ?_, hl'.2.2, List.nodup_singleton _, ?_⟩
      · rcases List.mem_append.1 h with h | h
        · exact hnot d₁ hs₁ h
        · exact hc (congrArg c (List.mem_singleton.1 h))
      · intro a ha b hb hab
        rw [List.mem_singleton] at hb
        exact hnot d₂ hs₂ (by rw [← hb, ← hab]; exact ha)
  have hlast : (d₁ :: (l' ++ [opposite d₂])).getLast? = some (opposite d₂) := by
    rw [← List.cons_append]
    exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
  exact hc ((baseCusp_iff c (l := d₁ :: (l' ++ [opposite d₂])) rfl hlast).1 (hz _ hcyc))

variable [DecidableEq Q]

variable (G) in
/-- **A properly coloured cycle**: a cycle without a cusp, at its base or elsewhere. -/
def IsProperCycle (x : V) (l : List (E × Bool)) : Prop :=
  G.IsCycle x l ∧ cusps c l = 0 ∧ ¬ BaseCusp c l

variable (G) in
/-- **`(x, α) → (y, β)` along `p`** (DGLV Definition 3.1): `p` is a path from `x` to `y`, with a
dart and without a cusp, whose first edge is not of colour `α` and whose last edge is of colour
`β`. -/
def Reaches (x : V) (α : Q) (p : List (E × Bool)) (y : V) (β : Q) : Prop :=
  G.IsPath x p y ∧ cusps c p = 0 ∧ (∃ d ∈ p.head?, c d.1 ≠ α) ∧ ∃ d ∈ p.getLast?, c d.1 = β

variable (G) in
/-- **`(x, α) ◁ (y, β)`** (DGLV Definition 3.1): `(x, α) → (y, β)` along a path `p` such that
whenever `(y, β) → (t, τ)` along some path, the vertex `t` is not a vertex of `p`. -/
def Precedes (a b : V × Q) : Prop :=
  ∃ p, G.Reaches c a.1 a.2 p b.1 b.2 ∧
    ∀ q t τ, G.Reaches c b.1 b.2 q t τ → t ∉ G.visits a.1 p

/-- A first part of a path along which `(y, β) → (t, τ)`, ending with a dart `e`, gives
`(y, β) → (target e, colour of e)` (DGLV Remark 3.2). -/
theorem Reaches.prefix {y t : V} {β τ : Q} {s r : List (E × Bool)} {e : E × Bool}
    (hq : G.Reaches c y β (s ++ e :: r) t τ) :
    G.Reaches c y β (s ++ [e]) (G.target e) (c e.1) := by
  obtain ⟨hpath, hpc, ⟨f, hf, hfβ⟩, -⟩ := hq
  have hw : G.IsWalk y (s ++ [e]) (G.target e) := hpath.1.prefix_cons
  have hsplit : s ++ e :: r = (s ++ [e]) ++ r := by simp
  rw [hsplit] at hpath hpc
  refine ⟨hpath.prefix hw, ?_, ⟨f, ?_, hfβ⟩, ⟨e, by simp, rfl⟩⟩
  · have := cusps_add_le_append c (s ++ [e]) r
    omega
  · rwa [head?_append_singleton s e r]

/-- **Composition** (DGLV Lemma 3.3): if `(x, α) ◁ (y, β)` along `p` and `(y, β) → (t, τ)` along
`q`, then `(x, α) → (t, τ)` along `p` followed by `q`. -/
theorem reaches_append {x y t : V} {α β τ : Q} {p q : List (E × Bool)}
    (hp : G.Reaches c x α p y β) (hp' : ∀ q t τ, G.Reaches c y β q t τ → t ∉ G.visits x p)
    (hq : G.Reaches c y β q t τ) : G.Reaches c x α (p ++ q) t τ := by
  have hoff : ∀ v ∈ q.map G.target, v ∉ G.visits x p := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    obtain ⟨s, r, rfl⟩ := List.append_of_mem he
    exact hp' _ _ _ (Reaches.prefix c hq)
  obtain ⟨hpath, hpc, ⟨a, ha, haα⟩, ⟨b, hb, hbβ⟩⟩ := hp
  obtain ⟨qpath, qpc, ⟨a', ha', ha'β⟩, ⟨b', hb', hb'τ⟩⟩ := hq
  have hne : ¬ c b.1 = c a'.1 := fun h => ha'β (h.symm.trans hbβ)
  refine ⟨hpath.append qpath hoff, ?_, ⟨a, ?_, haα⟩, ⟨b', ?_, hb'τ⟩⟩
  · rw [cusps_append_eq c hb ha', hpc, qpc]
    simp [hne]
  · obtain ⟨p₀, rfl⟩ := List.getLast?_eq_some_iff.1 hb
    rwa [List.head?_append_of_ne_nil (p₀ ++ [b]) (by simp)]
  · obtain ⟨q₀, rfl⟩ := List.head?_eq_some_iff.1 ha'
    rwa [List.getLast?_append_of_ne_nil p (List.cons_ne_nil _ _)]

/-- **`◁` is irreflexive** (DGLV Lemma 3.4): a path with a dart does not come back to its
start. -/
theorem not_precedes_self (a : V × Q) : ¬ G.Precedes c a a := by
  rintro ⟨p, ⟨hpath, -, ⟨d, hd, -⟩, -⟩, -⟩
  exact hpath.ne (by rintro rfl; simp at hd) rfl

/-- **`◁` is transitive** (DGLV Lemma 3.4). -/
theorem Precedes.trans {a b e : V × Q} (h₁ : G.Precedes c a b) (h₂ : G.Precedes c b e) :
    G.Precedes c a e := by
  obtain ⟨p, hp, hp'⟩ := h₁
  obtain ⟨q, hq, hq'⟩ := h₂
  refine ⟨p ++ q, reaches_append c hp hp' hq, fun r t τ hr => ?_⟩
  rw [visits_append, List.mem_append, not_or]
  exact ⟨hp' _ _ _ (reaches_append c hq hq' hr),
    fun ht => hq' r t τ hr (List.mem_cons_of_mem _ ht)⟩

/-- `(x, α) ◁ (y, β)` joins `x` to `y`. -/
theorem Precedes.joined {a b : V × Q} (h : G.Precedes c a b) : G.Joined a.1 b.1 := by
  obtain ⟨p, hp, -⟩ := h
  exact hp.1.1.joined

/-! ## Cusp minimization -/

/-- **Cusp minimization, the main case** (DGLV Lemma 2.5). Let a cycle `ω = A ++ B ++ C` with base
`x` and no cusp at `x` have a cusp at `u`, where `A` ends and `B` starts. Let `q` be a path from `u`
without a cusp, whose first edge is not of the colour of that cusp, to the vertex `y` where `B`
ends, and whose other vertices are not on `ω`. If `C` has no dart, assume also that the last edge of
`q` and the first edge of `A` differ in colour. Then some cycle is properly coloured, or
`A ++ q ++ C` is a cycle with base `x`, no cusp at `x` and fewer cusps than `ω`. -/
theorem cusp_minimization_after_cusp {x u y : V} {ω A B C q : List (E × Bool)}
    {a b f g k : E × Bool}
    (hωe : ω = A ++ (B ++ C)) (hω : G.IsCycle x ω) (hbase : ¬ BaseCusp c ω)
    (hA : G.IsWalk x A u) (hB : G.IsWalk u B y) (ha : A.getLast? = some a)
    (hb : B.head? = some b) (hk : A.head? = some k) (hcusp : c a.1 = c b.1)
    (hq : G.IsPath u q y) (hf : q.head? = some f) (hg : q.getLast? = some g)
    (hqc : cusps c q = 0) (hoff : ∀ v ∈ q.map G.target, v ≠ y → v ∉ G.visits x ω)
    (hfirst : c f.1 ≠ c a.1) (horient : C = [] → c g.1 ≠ c k.1) :
    (∃ z l, G.IsProperCycle c z l) ∨
      ∃ l, G.IsCycle x l ∧ ¬ BaseCusp c l ∧ cusps c l < cusps c ω := by
  subst hωe
  have hA0 : A ≠ [] := by rintro rfl; simp at ha
  have hB0 : B ≠ [] := by rintro rfl; simp at hb
  have hq0 : q ≠ [] := by rintro rfl; simp at hf
  -- the parts of the cycle
  have hApath : G.IsPath x A u := hω.isPath_prefix (by simp [hB0]) hA
  have hBCpath : G.IsPath u (B ++ C) x := hω.isPath_suffix hA0 hA
  have hBpath : G.IsPath u B y := hBCpath.prefix hB
  have hCpath : G.IsPath y C x := hBCpath.suffix hB
  -- the vertices and the edges of the cycle are distinct
  have htv := hω.2.2.1
  rw [List.map_append, List.nodup_append, List.map_append, List.nodup_append] at htv
  have hev := hω.2.2.2
  rw [List.map_append, List.nodup_append, List.map_append, List.nodup_append] at hev
  have huA : u ∈ A.map G.target := hA.mem_map_target hA0
  have hyB : y ∈ B.map G.target := hB.mem_map_target hB0
  have hsb : G.source b = u := by
    obtain ⟨B₀, rfl⟩ := List.head?_eq_some_iff.1 hb
    exact hB.2.1
  have hta : G.target a = u := by
    obtain ⟨A₀, rfl⟩ := List.getLast?_eq_some_iff.1 ha
    exact (isWalk_append_singleton.1 hA).2.2
  have haω : a ∈ A ++ (B ++ C) := List.mem_append_left _ (List.mem_of_getLast? ha)
  have hbω : b ∈ A ++ (B ++ C) :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_of_mem_head? hb))
  -- `q` has no edge of the cycle
  have hqe : ∀ e ∈ q, ∀ d ∈ A ++ (B ++ C), e.1 ≠ d.1 := by
    intro e he d hd hed
    have hsd := hω.1.source_mem_visits hd
    have htd := target_mem_visits (G := G) x hd
    have hse : G.source e ∈ G.visits x (A ++ (B ++ C)) ∧
        G.target e ∈ G.visits x (A ++ (B ++ C)) := by
      rcases ends_of_fst_eq (G := G) hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hsd, h2 ▸ htd⟩
      · exact ⟨h1 ▸ htd, h2 ▸ hsd⟩
    have hte : G.target e = y := by
      by_contra hne
      exact hoff _ (List.mem_map_of_mem he) hne hse.2
    have hse' : G.source e = u := by
      rcases List.mem_cons.1 (hq.1.source_mem_visits he) with h' | h'
      · exact h'
      · exfalso
        by_cases hy : G.source e = y
        · exact hq.source_ne_target he (hy.trans hte.symm)
        · exact hoff _ h' hy hse.1
    have hef : e = f := by
      obtain ⟨q₀, rfl⟩ := List.head?_eq_some_iff.1 hf
      exact hq.eq_of_source_eq he (List.mem_cons_self ..) (hse'.trans hq.1.2.1.symm)
    have hsf : G.source f = u := by rw [← hef]; exact hse'
    rw [hef] at hed
    rcases ends_of_fst_eq (G := G) hed with ⟨h1, -⟩ | ⟨h1, -⟩
    · have hdb : d = b := hω.eq_of_source_eq hd hbω (h1.symm.trans (hsf.trans hsb.symm))
      rw [hdb] at hed
      exact hfirst ((congrArg c hed).trans hcusp.symm)
    · have hda : d = a := hω.eq_of_target_eq hd haω (h1.symm.trans (hsf.trans hta.symm))
      rw [hda] at hed
      exact hfirst (congrArg c hed)
  -- the vertices of `q` are not on `A` or `C`
  have hqoff : ∀ v ∈ q.map G.target, v ∉ A.map G.target ∧ v ∉ C.map G.target := by
    intro v hv
    by_cases hvy : v = y
    · rw [hvy]
      exact ⟨fun h' => htv.2.2 y h' y (List.mem_append_left _ hyB) rfl,
        fun h' => htv.2.1.2.2 y hyB y h' rfl⟩
    · have hv' := hoff v hv hvy
      refine ⟨fun h' => hv' (List.mem_cons_of_mem _ ?_),
        fun h' => hv' (List.mem_cons_of_mem _ ?_)⟩
      · rw [List.map_append]
        exact List.mem_append_left _ h'
      · rw [List.map_append, List.map_append]
        exact List.mem_append_right _ (List.mem_append_right _ h')
  -- `q` followed by `C` is a path from `u` to `x`
  have hqC : G.IsPath u (q ++ C) x := by
    refine hq.append hCpath fun v hv hvq => ?_
    rcases List.mem_cons.1 hvq with h' | h'
    · exact htv.2.2 v (h' ▸ huA) v (List.mem_append_right _ hv) rfl
    · exact (hqoff v h').2 hv
  -- the cycle `A ++ q ++ C`
  have hω' : G.IsCycle x (A ++ (q ++ C)) := by
    refine hApath.append_isCycle hqC hA0 (fun v hv _ hvA => ?_) (fun d hd d' hd' => ?_)
    · rw [List.map_append, List.mem_append] at hv
      rcases hv with hv | hv
      · exact (hqoff v hv).1 hvA
      · exact htv.2.2 v hvA v (List.mem_append_right _ hv) rfl
    · rcases List.mem_append.1 hd' with hd' | hd'
      · exact fun h' => hqe d' hd' d (List.mem_append_left _ hd) h'.symm
      · exact hev.2.2 _ (List.mem_map_of_mem hd) _
          (List.mem_append_right _ (List.mem_map_of_mem hd'))
  -- counting cusps
  have hqC_head : (q ++ C).head? = some f := by
    rw [List.head?_append_of_ne_nil q hq0, hf]
  have hBC_head : (B ++ C).head? = some b := by
    rw [List.head?_append_of_ne_nil B hB0, hb]
  have hfa : ¬ c a.1 = c f.1 := fun h' => hfirst h'.symm
  have hω_cusps : cusps c (A ++ (B ++ C)) = cusps c A + 1 + cusps c (B ++ C) := by
    rw [cusps_append_eq c ha hBC_head]
    simp [hcusp]
  have hω'_cusps : cusps c (A ++ (q ++ C)) = cusps c A + cusps c (q ++ C) := by
    rw [cusps_append_eq c ha hqC_head]
    simp [hfa]
  rcases C with _ | ⟨c₁, C₀⟩
  · -- `C` has no dart: `A ++ q` is a cycle with fewer cusps
    right
    refine ⟨A ++ (q ++ []), hω', ?_, ?_⟩
    · have hl₀ : (A ++ (q ++ [])).head? = some k := by
        rw [List.head?_append_of_ne_nil A hA0, hk]
      have hl₁ : (A ++ (q ++ [])).getLast? = some g := by
        rw [List.append_nil, List.getLast?_append_of_ne_nil A hq0, hg]
      rw [baseCusp_iff c hl₀ hl₁]
      exact fun h' => horient rfl h'.symm
    · rw [hω_cusps, hω'_cusps]
      simp only [List.append_nil, hqc]
      omega
  · obtain ⟨bl, hbl⟩ := exists_getLast?_eq_some hB0
    have hBC_cusps : cusps c (B ++ c₁ :: C₀) = cusps c B +
        (if c bl.1 = c c₁.1 then 1 else 0) + cusps c (c₁ :: C₀) := cusps_append_eq c hbl rfl
    have hqC_cusps : cusps c (q ++ c₁ :: C₀) = cusps c q +
        (if c g.1 = c c₁.1 then 1 else 0) + cusps c (c₁ :: C₀) := cusps_append_eq c hg rfl
    by_cases hlt : cusps c (A ++ (q ++ c₁ :: C₀)) < cusps c (A ++ (B ++ c₁ :: C₀))
    · right
      refine ⟨_, hω', fun h' => hbase ((baseCusp_congr c ?_ ?_).1 h'), hlt⟩
      · rw [List.head?_append_of_ne_nil A hA0, List.head?_append_of_ne_nil A hA0]
      · rw [← List.append_assoc, ← List.append_assoc,
          List.getLast?_append_of_ne_nil (A ++ B) (List.cons_ne_nil _ _),
          List.getLast?_append_of_ne_nil (A ++ q) (List.cons_ne_nil _ _)]
    · -- otherwise `q` and `B` backwards make a properly coloured cycle with base `u`
      left
      rw [hω_cusps, hω'_cusps, hBC_cusps, hqC_cusps, hqc] at hlt
      have key : c g.1 = c c₁.1 ∧ cusps c B = 0 ∧ ¬ c bl.1 = c c₁.1 := by
        split_ifs at hlt <;> first
          | omega
          | exact ⟨‹c g.1 = c c₁.1›, by omega, ‹¬ c bl.1 = c c₁.1›⟩
      obtain ⟨hgc, hBc, hbc⟩ := key
      have hrev_head : (reverseDarts B).head? = some (opposite bl) := by
        simp [head?_reverseDarts, hbl]
      have hrev_last : (reverseDarts B).getLast? = some (opposite b) := by
        simp [getLast?_reverseDarts, hb]
      have hrev0 : reverseDarts B ≠ [] := by simpa using hB0
      refine ⟨u, q ++ reverseDarts B, ?_, ?_, ?_⟩
      · refine hq.append_isCycle hBpath.reverse hq0 (fun v hv _ hvq => ?_)
          (fun e he d' hd' => ?_)
        · rw [map_target_reverseDarts, List.mem_reverse] at hv
          have hvy : v ≠ y := by
            intro hvy
            have hnd := hBpath.2.1
            rw [hBpath.1.visits_eq, List.nodup_append] at hnd
            exact hnd.2.2 v hv y (List.mem_singleton_self y) hvy
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
          exact hoff _ hvq hvy (hω.1.source_mem_visits
            (List.mem_append_right _ (List.mem_append_left _ hd)))
        · exact hqe e he (opposite d') (List.mem_append_right _
            (List.mem_append_left _ (mem_reverseDarts.1 hd')))
      · rw [cusps_append_eq c hg hrev_head, hqc, cusps_reverseDarts, hBc]
        have hne : ¬ c g.1 = c bl.1 := by
          rw [hgc]
          exact fun h' => hbc h'.symm
        simp [hne]
      · have h1 : (q ++ reverseDarts B).head? = some f := by
          rw [List.head?_append_of_ne_nil q hq0, hf]
        have h2 : (q ++ reverseDarts B).getLast? = some (opposite b) := by
          rw [List.getLast?_append_of_ne_nil q hrev0, hrev_last]
        rw [baseCusp_iff c h1 h2, opposite_fst, ← hcusp]
        exact hfirst

/-- **Cusp minimization** (DGLV Lemma 2.5). Let a cycle `ω = A ++ R` with base `x` and no cusp at
`x` have a cusp at `u`, where `A` ends and `R` starts. Let `q` be a path from `u` without a cusp,
whose first edge is not of the colour of that cusp, to a vertex `y` of `ω`, and whose other
vertices are not on `ω`. Then some cycle is properly coloured, or some cycle with base `x` has no
cusp at `x` and fewer cusps than `ω`. -/
theorem cusp_minimization {x u y : V} {ω A R q : List (E × Bool)} {a b f : E × Bool}
    (hωe : ω = A ++ R) (hω : G.IsCycle x ω) (hbase : ¬ BaseCusp c ω)
    (hA : G.IsWalk x A u) (ha : A.getLast? = some a) (hb : R.head? = some b)
    (hcusp : c a.1 = c b.1) (hq : G.IsPath u q y) (hf : q.head? = some f)
    (hqc : cusps c q = 0) (hy : y ∈ G.visits x ω)
    (hoff : ∀ v ∈ q.map G.target, v ≠ y → v ∉ G.visits x ω) (hfirst : c f.1 ≠ c a.1) :
    (∃ z l, G.IsProperCycle c z l) ∨
      ∃ l, G.IsCycle x l ∧ ¬ BaseCusp c l ∧ cusps c l < cusps c ω := by
  subst hωe
  have hA0 : A ≠ [] := by rintro rfl; simp at ha
  have hR0 : R ≠ [] := by rintro rfl; simp at hb
  have hq0 : q ≠ [] := by rintro rfl; simp at hf
  have hR : G.IsWalk u R x := by
    obtain ⟨u', h₁, h₂⟩ := isWalk_append.1 hω.1
    rwa [hA.eq_of_isWalk h₁]
  obtain ⟨g, hg⟩ := exists_getLast?_eq_some hq0
  obtain ⟨k, hk⟩ := exists_head?_eq_some hA0
  obtain ⟨rl, hrl⟩ := exists_getLast?_eq_some hR0
  -- the reversed cycle
  have hωr : G.IsCycle x (reverseDarts (A ++ R)) := hω.reverse
  have hbaser : ¬ BaseCusp c (reverseDarts (A ++ R)) := by rwa [baseCusp_reverseDarts]
  have hoffr : ∀ v ∈ q.map G.target, v ≠ y → v ∉ G.visits x (reverseDarts (A ++ R)) :=
    fun v hv hvy => by rw [hω.mem_visits_reverseDarts]; exact hoff v hv hvy
  have hRr_last : (reverseDarts R).getLast? = some (opposite b) := by
    simp [getLast?_reverseDarts, hb]
  have hRr_head : (reverseDarts R).head? = some (opposite rl) := by
    simp [head?_reverseDarts, hrl]
  have hcuspr : c (opposite b).1 = c (opposite a).1 := hcusp.symm
  have hfirstr : c f.1 ≠ c (opposite b).1 := fun h' => hfirst (h'.trans hcusp.symm)
  have hconv : ((∃ z l, G.IsProperCycle c z l) ∨
      ∃ l, G.IsCycle x l ∧ ¬ BaseCusp c l ∧ cusps c l < cusps c (reverseDarts (A ++ R))) →
      ((∃ z l, G.IsProperCycle c z l) ∨
      ∃ l, G.IsCycle x l ∧ ¬ BaseCusp c l ∧ cusps c l < cusps c (A ++ R)) := by
    rw [cusps_reverseDarts]
    exact id
  by_cases hyx : y = x
  · -- `q` ends at the base: orient the cycle by the colour of the last edge of `q`
    rw [hyx] at hq hoff hoffr
    by_cases hgk : c g.1 = c k.1
    · have hAr_head : (reverseDarts A).head? = some (opposite a) := by
        simp [head?_reverseDarts, ha]
      refine hconv (cusp_minimization_after_cusp c (C := []) (by simp) hωr hbaser hR.reverse
        hA.reverse hRr_last hAr_head hRr_head hcuspr hq hf hg hqc hoffr hfirstr fun _ hgr => ?_)
      have hl₀ : (A ++ R).head? = some k := by rw [List.head?_append_of_ne_nil A hA0, hk]
      have hl₁ : (A ++ R).getLast? = some rl := by
        rw [List.getLast?_append_of_ne_nil A hR0, hrl]
      exact hbase ((baseCusp_iff c hl₀ hl₁).2 (hgk.symm.trans hgr))
    · exact cusp_minimization_after_cusp c (C := []) (by simp) hω hbase hA hR ha hb hk hcusp hq
        hf hg hqc hoff hfirst fun _ => hgk
  · have hy' : y ∈ (A ++ R).map G.target := (List.mem_cons.1 hy).resolve_left hyx
    rw [List.map_append, List.mem_append] at hy'
    rcases hy' with hyA | hyR
    · -- `y` is on `A`: reverse the cycle
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hyA
      obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hd
      have hA₂ : A₂ ≠ [] := by
        rintro rfl
        exact hq.ne hq0 (isWalk_append_singleton.1 hA).2.2.symm
      have hW : G.IsWalk (G.target d) A₂ u := by
        obtain ⟨z, -, h₂⟩ := isWalk_append.1 hA
        exact (isWalk_cons.1 h₂).2.2
      have hA₂_last : A₂.getLast? = some a := by
        rw [← ha, show A₁ ++ d :: A₂ = (A₁ ++ [d]) ++ A₂ by simp,
          List.getLast?_append_of_ne_nil _ hA₂]
      have hA₂r_head : (reverseDarts A₂).head? = some (opposite a) := by
        simp [head?_reverseDarts, hA₂_last]
      refine hconv (cusp_minimization_after_cusp c (B := reverseDarts A₂)
        (C := reverseDarts (A₁ ++ [d])) (by simp) hωr hbaser hR.reverse hW.reverse hRr_last
        hA₂r_head hRr_head hcuspr hq hf hg hqc hoffr hfirstr fun h' => absurd h' (by simp))
    · -- `y` is on `R`, after `u`
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hyR
      obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem hd
      have hR₂ : R₂ ≠ [] := by
        rintro rfl
        exact hyx (isWalk_append_singleton.1 hR).2.2
      have hb' : (R₁ ++ [d]).head? = some b := by
        rw [head?_append_singleton R₁ d R₂]
        exact hb
      exact cusp_minimization_after_cusp c (B := R₁ ++ [d]) (C := R₂) (by simp) hω hbase hA
        hR.prefix_cons ha hb' hk hcusp hq hf hg hqc hoff hfirst fun h' => absurd h' hR₂

/-- **Cusp cycling** (DGLV Corollary 2.7). Let a cycle `ω = A ++ R` with base `x` and no cusp at `x`
have the fewest cusps among such cycles, and a cusp at `u`, where `A` ends and `R` starts. If no
cycle is properly coloured, a path from `u` without a cusp, whose first edge is not of the colour
of that cusp, does not end on `ω`. -/
theorem not_mem_visits_of_fewest_cusps (hpc : ∀ z l, ¬ G.IsProperCycle c z l) {x u t : V}
    {ω A R q : List (E × Bool)} {a b f : E × Bool} (hωe : ω = A ++ R) (hω : G.IsCycle x ω)
    (hbase : ¬ BaseCusp c ω)
    (hmin : ∀ l, G.IsCycle x l → ¬ BaseCusp c l → cusps c ω ≤ cusps c l)
    (hA : G.IsWalk x A u) (ha : A.getLast? = some a) (hb : R.head? = some b)
    (hcusp : c a.1 = c b.1) (hq : G.IsPath u q t) (hf : q.head? = some f)
    (hqc : cusps c q = 0) (hfirst : c f.1 ≠ c a.1) : t ∉ G.visits x ω := by
  intro ht
  have hq0 : q ≠ [] := by rintro rfl; simp at hf
  obtain ⟨s, e, r, rfl, he, hs⟩ := hq.1.exists_cut hq0 (· ∈ G.visits x ω) ht
  have hsplit : s ++ e :: r = (s ++ [e]) ++ r := by simp
  have hpre : G.IsPath u (s ++ [e]) (G.target e) :=
    (show G.IsPath u ((s ++ [e]) ++ r) t by rw [← hsplit]; exact hq).prefix hq.1.prefix_cons
  have hpc' : cusps c (s ++ [e]) = 0 := by
    have := cusps_add_le_append c (s ++ [e]) r
    rw [← hsplit] at this
    omega
  have hf' : (s ++ [e]).head? = some f := by
    rw [head?_append_singleton s e r]
    exact hf
  have hoff : ∀ v ∈ (s ++ [e]).map G.target, v ≠ G.target e → v ∉ G.visits x ω := by
    intro v hv hve
    rw [List.map_append, List.mem_append] at hv
    rcases hv with hv | hv
    · exact hs v hv
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
      exact absurd hv hve
  rcases cusp_minimization c hωe hω hbase hA ha hb hcusp hpre hf' hpc' he hoff hfirst with
    ⟨z, l, hl⟩ | ⟨l, hl, hlb, hlt⟩
  · exact hpc z l hl
  · exact absurd (hmin l hl hlb) (Nat.not_le.2 hlt)

/-- Some list with a property has the fewest cusps among such lists. -/
theorem exists_fewest_cusps {P : List (E × Bool) → Prop} {l : List (E × Bool)} (hl : P l) :
    ∃ ω, P ω ∧ ∀ l', P l' → cusps c ω ≤ cusps c l' := by
  suffices h : ∀ n, ∀ l, P l → cusps c l ≤ n → ∃ ω, P ω ∧ ∀ l', P l' → cusps c ω ≤ cusps c l'
    from h _ l hl (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun l hl h0 => ⟨l, hl, fun l' _ => by omega⟩
  | succ n ih =>
    intro l hl hn
    by_cases hmin : ∀ l', P l' → cusps c l ≤ cusps c l'
    · exact ⟨l, hl, hmin⟩
    · obtain ⟨l', hl', hlt⟩ : ∃ l', P l' ∧ cusps c l' < cusps c l := by
        by_contra hc
        exact hmin fun l' hl' => Nat.le_of_not_lt fun h => hc ⟨l', hl', h⟩
      exact ih l' hl' (by omega)

/-! ## The order and a splitting vertex -/

/-- **DGLV Proposition 3.5.** If no cycle is properly coloured and `z` is not splitting, then for
every colour `α` some cusp-point `(u, β)` has `(z, α) ◁ (u, β)`. -/
theorem exists_precedes (hpc : ∀ z l, ¬ G.IsProperCycle c z l) {z : V}
    (hz : ¬ G.Splitting c z) (α : Q) :
    ∃ u β, G.CuspPoint c u β ∧ G.Precedes c (z, α) (u, β) := by
  -- a cycle with base `z`, no cusp at `z`, and the fewest cusps
  obtain ⟨l₀, hl₀, hb₀⟩ : ∃ l, G.IsCycle z l ∧ ¬ BaseCusp c l := by
    by_contra h
    exact hz fun l hl => by_contra fun hb => h ⟨l, hl, hb⟩
  obtain ⟨ω₀, ⟨hω₀, hb₀'⟩, hmin₀⟩ :=
    exists_fewest_cusps c (P := fun l => G.IsCycle z l ∧ ¬ BaseCusp c l) ⟨hl₀, hb₀⟩
  -- oriented so that its first edge is not of colour `α`
  obtain ⟨ω, hω, hbase, hmin, hhead⟩ : ∃ ω, G.IsCycle z ω ∧ ¬ BaseCusp c ω ∧
      (∀ l, G.IsCycle z l → ¬ BaseCusp c l → cusps c ω ≤ cusps c l) ∧
      ∀ d ∈ ω.head?, c d.1 ≠ α := by
    obtain ⟨k, hk⟩ := exists_head?_eq_some hω₀.2.1
    obtain ⟨kl, hkl⟩ := exists_getLast?_eq_some hω₀.2.1
    by_cases hkα : c k.1 = α
    · refine ⟨reverseDarts ω₀, hω₀.reverse, by rwa [baseCusp_reverseDarts], ?_, ?_⟩
      · rw [cusps_reverseDarts]
        exact fun l hl hlb => hmin₀ l ⟨hl, hlb⟩
      · intro d hd
        rw [head?_reverseDarts, hkl] at hd
        have hdk : opposite kl = d := Option.some.inj (Option.mem_def.1 hd)
        subst hdk
        rw [opposite_fst, ← hkα]
        exact fun h' => hb₀' ((baseCusp_iff c hk hkl).2 h'.symm)
    · refine ⟨ω₀, hω₀, hb₀', fun l hl hlb => hmin₀ l ⟨hl, hlb⟩, fun d hd => ?_⟩
      have hkd : k = d := Option.some.inj (hk.symm.trans (Option.mem_def.1 hd))
      rw [← hkd]
      exact hkα
  -- `ω` has a cusp, as no cycle is properly coloured; take the first one
  have hpos : 0 < cusps c ω := by
    rcases Nat.eq_zero_or_pos (cusps c ω) with h0 | h0
    · exact (hpc z ω ⟨hω, h0, hbase⟩).elim
    · exact h0
  obtain ⟨s, d, d', t, rfl, hdd', hs⟩ := exists_first_cusp c hpos
  have hd : d ∈ s ++ d :: d' :: t := by simp
  have hd' : d' ∈ s ++ d :: d' :: t := by simp
  have hsd' : G.source d' = G.target d := by
    obtain ⟨y, -, h₂⟩ := isWalk_append.1 hω.1
    exact h₂.2.2.2.1
  have hdd'e : d.1 ≠ d'.1 := by
    intro h'
    have h := hω.2.2.2
    rw [List.map_append, List.map_cons, List.map_cons] at h
    exact (List.nodup_cons.1 h.of_append_right).1 (by rw [h']; exact List.mem_cons_self ..)
  have hsplit : s ++ d :: d' :: t = (s ++ [d]) ++ (d' :: t) := by simp
  have hcp : G.CuspPoint c (G.target d) (c d.1) :=
    ⟨d.1, hω.1.fst_mem hd, d'.1, hω.1.fst_mem hd', hdd'e, rfl, hdd'.symm, target_mem_ends d,
      by rw [← hsd']; exact source_mem_ends d'⟩
  obtain ⟨k, hk⟩ := exists_head?_eq_some (show s ++ [d] ≠ [] by simp)
  refine ⟨G.target d, c d.1, hcp, s ++ [d], ⟨?_, hs, ⟨k, hk, ?_⟩, ⟨d, by simp, rfl⟩⟩, ?_⟩
  · have hω2 : G.IsCycle z ((s ++ [d]) ++ (d' :: t)) := by rw [← hsplit]; exact hω
    exact hω2.isPath_prefix (List.cons_ne_nil _ _) hω.1.prefix_cons
  · exact hhead k (by rw [← head?_append_singleton s d (d' :: t)]; exact hk)
  · rintro q t' τ ⟨hq, hqc, ⟨f, hf, hfβ⟩, -⟩ ht'
    have hvis : t' ∈ G.visits z (s ++ d :: d' :: t) := by
      rw [hsplit, visits_append]
      exact List.mem_append_left _ ht'
    exact not_mem_visits_of_fewest_cusps c hpc hsplit hω hbase hmin hω.1.prefix_cons (by simp) rfl
      hdd' hq hf hqc hfβ hvis

/-- In a list, a relation that is irreflexive and transitive has a maximal element among the
elements of a property, if one has it. -/
private theorem exists_maximal {α : Type*} {r : α → α → Prop} (hirr : ∀ a, ¬ r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) :
    ∀ (L : List α) (P : α → Prop), (∀ a, P a → a ∈ L) → (∃ a, P a) →
      ∃ m, P m ∧ ∀ b, P b → ¬ r m b
  | [], _, hL, ⟨a, ha⟩ => by simpa using hL a ha
  | x :: L, P, hL, ⟨a, ha⟩ => by
    by_cases h' : ∃ a, P a ∧ a ≠ x
    · obtain ⟨m, ⟨hm, -⟩, hmax⟩ := exists_maximal hirr htrans L (fun y => P y ∧ y ≠ x)
        (fun y hy => (List.mem_cons.1 (hL y hy.1)).resolve_left hy.2) h'
      by_cases hx : P x ∧ r m x
      · refine ⟨x, hx.1, fun b hb hxb => ?_⟩
        by_cases hbx : b = x
        · rw [hbx] at hxb
          exact hirr x hxb
        · exact hmax b ⟨hb, hbx⟩ (htrans _ _ _ hx.2 hxb)
      · refine ⟨m, hm, fun b hb hmb => ?_⟩
        by_cases hbx : b = x
        · rw [hbx] at hb hmb
          exact hx ⟨hb, hmb⟩
        · exact hmax b ⟨hb, hbx⟩ hmb
    · refine ⟨a, ha, fun b hb hab => ?_⟩
      have hax : a = x := by
        by_contra hax
        exact h' ⟨a, ha, hax⟩
      have hbx : b = x := by
        by_contra hbx
        exact h' ⟨b, hb, hbx⟩
      rw [hax, hbx] at hab
      exact hirr x hab

/-- **A splitting vertex** (Theorem Y_C; DGLV Theorem 3.6, with the cusp-points joined to `x` for
its parameter `P`). If no cycle is properly coloured and some cusp-point is joined to `x`, some
cusp-point `(z, β)` joined to `x` has `z` splitting. -/
theorem exists_splitting (hpc : ∀ z l, ¬ G.IsProperCycle c z l) {x : V}
    (h : ∃ u β, G.CuspPoint c u β ∧ G.Joined x u) :
    ∃ z β, G.CuspPoint c z β ∧ G.Joined x z ∧ G.Splitting c z := by
  classical
  let L : List (V × Q) :=
    G.edges.toList.flatMap fun e => [((G.ends e).1, c e), ((G.ends e).2, c e)]
  have hL : ∀ a : V × Q, G.CuspPoint c a.1 a.2 ∧ G.Joined x a.1 → a ∈ L := by
    rintro ⟨u, β⟩ ⟨⟨e₁, he₁, -, -, -, hc₁, -, hend, -⟩, -⟩
    simp only [L, List.mem_flatMap, Finset.mem_toList, List.mem_cons, List.not_mem_nil,
      or_false]
    refine ⟨e₁, he₁, ?_⟩
    rcases hend with h1 | h1
    · left
      rw [h1, hc₁]
    · right
      rw [h1, hc₁]
  obtain ⟨u₀, β₀, hu₀, hxu₀⟩ := h
  obtain ⟨m, ⟨hm, hxm⟩, hmax⟩ := exists_maximal (r := G.Precedes c) (not_precedes_self c)
    (fun _ _ _ h₁ h₂ => h₁.trans c h₂) L (fun a => G.CuspPoint c a.1 a.2 ∧ G.Joined x a.1) hL
    ⟨(u₀, β₀), hu₀, hxu₀⟩
  refine ⟨m.1, m.2, hm, hxm, fun l hl => ?_⟩
  by_contra hb
  obtain ⟨u, β, hu, hprec⟩ := exists_precedes c hpc (z := m.1) (fun hs => hb (hs l hl)) m.2
  exact hmax (u, β) ⟨hu, hxm.trans hprec.joined⟩ hprec

end Coloured

end Multigraph

end TranscendentalSyntax.Graphs
