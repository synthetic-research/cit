import TranscendentalSyntaxMathlib.Graphs.Multigraphs

/-!
# Forests and contraction

A finite multigraph is a *forest* (`Multigraph.Acyclic`) when every edge is a bridge: its ends are
not joined without it. A loop, and either of two edges with the same ends, are not bridges. This
module prepares a proof of Fleury and Retoré's theorem, which Paper III (Logic) at main 1bc4e5e9
cites in Section 5, the paragraph "Formulas and proofs" (before Section 5.1), and uses for the
clause of Lemma 5.3 (LOG-048) on mix nets. The paper states nothing proved here; these are the
facts on forests that the proof needs, for any multigraph.

* **Paths along paths** (`Multigraph.Joined.map`): if each edge of `G` has its ends, mapped by
  `φ`, joined in `H`, every path of `G` maps to a path of `H`, even with other edges.
* **Fewer edges** (`Multigraph.Acyclic.mono`): some of the edges of a forest form a forest.
* **One edge more or less** (`Multigraph.Joined.eraseEdge_or`, `Multigraph.acyclic_iff_eraseEdge`):
  a path either avoids an edge `e` or runs from one end of `e` to the other without it; so `G` is
  a forest exactly when `G` without `e` is a forest in which the ends of `e` are not joined.
* **Renaming the edges** (`Multigraph.acyclic_iff_of_injOn`): a one-to-one renaming of the edges
  that keeps their ends keeps forests.
* **Components** (`Multigraph.component`, `Multigraph.mem_component`,
  `Multigraph.component_eq_iff`): the component of `x` is the set of vertices joined to `x`; two
  vertices have the same component exactly when they are joined.
* **Contraction** (`Multigraph.restrict`, `Multigraph.contract`, `Multigraph.Contracts`,
  `Multigraph.Contracts.joined_iff`, `Multigraph.Contracts.acyclic`,
  `Multigraph.Contracts.acyclic_of`, `Multigraph.contracts_component`): contract the edges `S` of
  `G` along a map `φ` of the vertices that identifies exactly the vertices joined by edges of
  `S`, for instance their components. Then two vertices are joined in `G` exactly when their
  images are joined in the contraction. A forest contracts to a forest; conversely, when the
  edges of `S` form a forest, `G` is a forest if its contraction is one. For an edge of `S`, take
  the last time a path of `G` without it leaves the part of `S` around its first end: the edge it
  leaves by is not in `S`, and the rest of the path joins the ends of that edge in the
  contraction without it.

Package declarations used: `Multigraph`, `Multigraph.Joins`, `Multigraph.Joined`,
`Multigraph.eraseEdge`, `Multigraph.eraseEdge_edges`, `Multigraph.mapVerts`,
`Multigraph.Joined.symm`, `Multigraph.Joined.mono`, `Multigraph.Joined.of_mapVerts` (from
`Multigraphs`). No core declarations are used.
-/

namespace TranscendentalSyntax.Graphs

universe u v w x

namespace Multigraph

variable {V : Type u} {W : Type w} {E : Type v} {E' : Type x}

/-! ## Forests -/

/-- **`G` is a forest**: every edge is a bridge, its ends not being joined without it. A loop,
and either of two edges with the same ends, are not bridges. -/
def Acyclic [DecidableEq E] (G : Multigraph V E) : Prop :=
  ∀ e ∈ G.edges, ¬ (G.eraseEdge e).Joined (G.ends e).1 (G.ends e).2

/-- **Paths along paths**: if each edge of `G` has its ends, mapped by `φ`, joined in `H`, then a
path of `G` maps to a path of `H`. -/
theorem Joined.map {G : Multigraph V E} {H : Multigraph W E'} (φ : V → W)
    (hGH : ∀ e ∈ G.edges, H.Joined (φ (G.ends e).1) (φ (G.ends e).2)) {a b : V}
    (h : G.Joined a b) : H.Joined (φ a) (φ b) := by
  induction h with
  | refl => exact .refl
  | @tail c d _ hcd ih =>
    obtain ⟨e, he, hcd | hcd⟩ := hcd
    · have h' := hGH e he
      rw [hcd] at h'
      exact ih.trans h'
    · have h' := hGH e he
      rw [hcd] at h'
      exact ih.trans h'.symm

/-- **Some of the edges of a forest form a forest**, with the same ends. -/
theorem Acyclic.mono [DecidableEq E] {G H : Multigraph V E} (hG : G.Acyclic)
    (hE : H.edges ⊆ G.edges) (hends : ∀ e ∈ H.edges, H.ends e = G.ends e) : H.Acyclic := by
  intro e he h
  refine hG e (hE he) ?_
  rw [← hends e he]
  exact h.mono (G.eraseEdge e) (Finset.erase_subset_erase e hE)
    fun f hf => hends f (Finset.mem_of_mem_erase hf)

/-- **A path through an edge**: a path of `G` avoids the edge `e`, or it runs, without `e`, to
one end of `e`, and from the other end on. -/
theorem Joined.eraseEdge_or [DecidableEq E] {G : Multigraph V E} (e : E) {a b : V}
    (h : G.Joined a b) :
    (G.eraseEdge e).Joined a b ∨
      ((G.eraseEdge e).Joined a (G.ends e).1 ∧ (G.eraseEdge e).Joined (G.ends e).2 b) ∨
      ((G.eraseEdge e).Joined a (G.ends e).2 ∧ (G.eraseEdge e).Joined (G.ends e).1 b) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail c d _ hcd ih =>
    obtain ⟨f, hf, hfcd⟩ := hcd
    by_cases hfe : f = e
    · rw [hfe] at hfcd
      rcases hfcd with h' | h'
      · have h1 : (G.ends e).1 = c := by rw [h']
        have h2 : (G.ends e).2 = d := by rw [h']
        rw [h1, h2] at ih ⊢
        rcases ih with ih | ⟨ih1, ih2⟩ | ⟨ih1, -⟩
        · exact Or.inr (Or.inl ⟨ih, .refl⟩)
        · exact Or.inl (ih1.trans ih2.symm)
        · exact Or.inl ih1
      · have h1 : (G.ends e).1 = d := by rw [h']
        have h2 : (G.ends e).2 = c := by rw [h']
        rw [h1, h2] at ih ⊢
        rcases ih with ih | ⟨ih1, -⟩ | ⟨ih1, ih2⟩
        · exact Or.inr (Or.inr ⟨ih, .refl⟩)
        · exact Or.inl ih1
        · exact Or.inl (ih1.trans ih2.symm)
    · have hj : (G.eraseEdge e).Joins c d := ⟨f, Finset.mem_erase.2 ⟨hfe, hf⟩, hfcd⟩
      rcases ih with ih | ⟨ih1, ih2⟩ | ⟨ih1, ih2⟩
      · exact Or.inl (ih.tail hj)
      · exact Or.inr (Or.inl ⟨ih1, ih2.tail hj⟩)
      · exact Or.inr (Or.inr ⟨ih1, ih2.tail hj⟩)

/-- **One edge more or less**: `G` is a forest exactly when `G` without its edge `e` is a forest
in which the ends of `e` are not joined. -/
theorem acyclic_iff_eraseEdge [DecidableEq E] {G : Multigraph V E} {e : E} (he : e ∈ G.edges) :
    G.Acyclic ↔
      (G.eraseEdge e).Acyclic ∧ ¬ (G.eraseEdge e).Joined (G.ends e).1 (G.ends e).2 := by
  refine ⟨fun hG => ⟨hG.mono (Finset.erase_subset e G.edges) fun _ _ => rfl, hG e he⟩, ?_⟩
  rintro ⟨hG, hne⟩ f hf h
  by_cases hfe : f = e
  · rw [hfe] at h
    exact hne h
  have hf' : f ∈ (G.eraseEdge e).edges := Finset.mem_erase.2 ⟨hfe, hf⟩
  -- without `f` and `e`, a path is one of `G` without `e`, and one of `G` without `e` and `f`
  have hsub : ∀ {a b}, ((G.eraseEdge f).eraseEdge e).Joined a b →
      ((G.eraseEdge e).eraseEdge f).Joined a b := fun h' =>
    h'.mono _ (fun g hg => by simp only [eraseEdge_edges, Finset.mem_erase] at hg ⊢; tauto)
      fun _ _ => rfl
  have hsub' : ∀ {a b}, ((G.eraseEdge f).eraseEdge e).Joined a b →
      (G.eraseEdge e).Joined a b := fun h' =>
    h'.mono _ (fun g hg => by simp only [eraseEdge_edges, Finset.mem_erase] at hg ⊢; tauto)
      fun _ _ => rfl
  have hstep : (G.eraseEdge e).Joined (G.ends f).1 (G.ends f).2 := .single ⟨f, hf', Or.inl rfl⟩
  rcases h.eraseEdge_or e with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hG f hf' (hsub h')
  · exact hne (((hsub' h1).symm.trans hstep).trans (hsub' h2).symm)
  · exact hne ((hsub' h2).trans (hstep.symm.trans (hsub' h1)))

/-- **Renaming the edges**: if `ψ` maps the edges of `G` one to one onto those of `H`, keeping
their ends, then `G` is a forest exactly when `H` is. -/
theorem acyclic_iff_of_injOn [DecidableEq E] [DecidableEq E'] {G : Multigraph V E}
    {H : Multigraph V E'} (ψ : E → E') (hψ : Set.InjOn ψ G.edges)
    (hE : H.edges = G.edges.image ψ) (hends : ∀ e ∈ G.edges, H.ends (ψ e) = G.ends e) :
    G.Acyclic ↔ H.Acyclic := by
  constructor
  · intro hG f hf h
    rw [hE] at hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
    refine hG e he ?_
    rw [← hends e he]
    refine h.map id fun f' hf' => ?_
    obtain ⟨hne, hf'H⟩ := Finset.mem_erase.1 hf'
    rw [hE] at hf'H
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hf'H
    have hee : e' ≠ e := fun h => hne (h ▸ rfl)
    exact .single ⟨e', Finset.mem_erase.2 ⟨hee, he'⟩, Or.inl (by simp [hends e' he'])⟩
  · intro hH e he h
    refine hH (ψ e) (hE ▸ Finset.mem_image_of_mem ψ he) ?_
    rw [hends e he]
    refine h.map id fun e' he' => ?_
    obtain ⟨hne, he'G⟩ := Finset.mem_erase.1 he'
    have hψe : ψ e' ≠ ψ e := fun h => hne (hψ he'G he h)
    exact .single ⟨ψ e', Finset.mem_erase.2 ⟨hψe, hE ▸ Finset.mem_image_of_mem ψ he'G⟩,
      Or.inl (by simp [hends e' he'G])⟩

/-! ## Components -/

open Classical in
/-- **The component of `x`**: the vertices of `G` joined to `x`. -/
noncomputable def component (G : Multigraph V E) (x : V) : Finset V :=
  G.verts.filter (G.Joined x)

theorem mem_component {G : Multigraph V E} {x y : V} :
    y ∈ G.component x ↔ y ∈ G.verts ∧ G.Joined x y := by
  classical
  simp only [component, Finset.mem_filter]

/-- **Two vertices have the same component exactly when they are joined.** -/
theorem component_eq_iff {G : Multigraph V E} {x y : V} (hy : y ∈ G.verts) :
    G.component x = G.component y ↔ G.Joined x y := by
  constructor
  · intro h
    have hyy : y ∈ G.component y := mem_component.2 ⟨hy, .refl⟩
    rw [← h] at hyy
    exact (mem_component.1 hyy).2
  · intro h
    ext z
    simp only [mem_component]
    exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, h.symm.trans hxz⟩, fun ⟨hz, hyz⟩ => ⟨hz, h.trans hyz⟩⟩

/-! ## Contraction -/

/-- **The edges `S` of `G`**, on the vertices of `G`. -/
def restrict (G : Multigraph V E) (S : Finset E) : Multigraph V E :=
  ⟨G.verts, S, G.ends⟩

/-- **The contraction of the edges `S` of `G` along `φ`**: the image under `φ` of `G` without the
edges of `S`. When `φ` identifies exactly the vertices that edges of `S` join
(`Multigraph.Contracts`), it contracts each part of `G` that `S` joins to one vertex. -/
def contract [DecidableEq W] [DecidableEq E] (G : Multigraph V E) (S : Finset E) (φ : V → W) :
    Multigraph W E :=
  (G.restrict (G.edges \ S)).mapVerts φ

@[simp] theorem restrict_verts (G : Multigraph V E) (S : Finset E) :
    (G.restrict S).verts = G.verts := rfl

@[simp] theorem restrict_edges (G : Multigraph V E) (S : Finset E) : (G.restrict S).edges = S :=
  rfl

@[simp] theorem restrict_ends (G : Multigraph V E) (S : Finset E) :
    (G.restrict S).ends = G.ends := rfl

@[simp] theorem contract_edges [DecidableEq W] [DecidableEq E] (G : Multigraph V E)
    (S : Finset E) (φ : V → W) : (G.contract S φ).edges = G.edges \ S := rfl

@[simp] theorem contract_ends [DecidableEq W] [DecidableEq E] (G : Multigraph V E)
    (S : Finset E) (φ : V → W) (e : E) :
    (G.contract S φ).ends e = (φ (G.ends e).1, φ (G.ends e).2) := rfl

/-- **`φ` contracts the edges `S` of `G`**: `S` is a set of edges of `G`, the ends of the edges
are vertices, and two vertices have the same image exactly when edges of `S` join them. -/
structure Contracts (G : Multigraph V E) (S : Finset E) (φ : V → W) : Prop where
  subset : S ⊆ G.edges
  ends_mem : ∀ e ∈ G.edges, (G.ends e).1 ∈ G.verts ∧ (G.ends e).2 ∈ G.verts
  eq_iff : ∀ x ∈ G.verts, ∀ y ∈ G.verts, φ x = φ y ↔ (G.restrict S).Joined x y

/-- **The components of the edges `S` contract them.** -/
theorem contracts_component {G : Multigraph V E} {S : Finset E} (hS : S ⊆ G.edges)
    (hends : ∀ e ∈ G.edges, (G.ends e).1 ∈ G.verts ∧ (G.ends e).2 ∈ G.verts) :
    G.Contracts S (G.restrict S).component :=
  ⟨hS, hends, fun _ _ _ hy => component_eq_iff hy⟩

namespace Contracts

variable [DecidableEq W] [DecidableEq E] {G : Multigraph V E} {S : Finset E} {φ : V → W}

omit [DecidableEq W] [DecidableEq E] in
/-- A path of edges of `S` is a path of `G`. -/
theorem joined_of_restrict (hc : G.Contracts S φ) {x y : V} (h : (G.restrict S).Joined x y) :
    G.Joined x y :=
  h.mono G hc.subset fun _ _ => rfl

omit [DecidableEq W] [DecidableEq E] in
/-- The ends of an edge of `S` have the same image. -/
theorem eq_of_mem (hc : G.Contracts S φ) {e : E} (he : e ∈ S) :
    φ (G.ends e).1 = φ (G.ends e).2 :=
  (hc.eq_iff _ (hc.ends_mem e (hc.subset he)).1 _ (hc.ends_mem e (hc.subset he)).2).2
    (.single ⟨e, he, Or.inl rfl⟩)

/-- **Paths go down to the contraction.** -/
theorem joined_map (hc : G.Contracts S φ) {a b : V} (h : G.Joined a b) :
    (G.contract S φ).Joined (φ a) (φ b) := by
  refine h.map φ fun e he => ?_
  by_cases heS : e ∈ S
  · rw [hc.eq_of_mem heS]
  · exact .single ⟨e, Finset.mem_sdiff.2 ⟨he, heS⟩, Or.inl rfl⟩

/-- **Two vertices are joined in `G` exactly when their images are joined in the
contraction.** -/
theorem joined_iff (hc : G.Contracts S φ) {a b : V} (ha : a ∈ G.verts) (hb : b ∈ G.verts) :
    (G.contract S φ).Joined (φ a) (φ b) ↔ G.Joined a b := by
  refine ⟨fun h => ?_, hc.joined_map⟩
  obtain ⟨v, hv, hvb, hav⟩ := Joined.of_mapVerts (G₀ := G.restrict (G.edges \ S)) (G₁ := G)
    (S := G.verts) (fun e he => hc.ends_mem e (Finset.mem_sdiff.1 he).1)
    (fun x y ⟨e, he, hxy⟩ => ⟨e, (Finset.mem_sdiff.1 he).1, hxy⟩)
    (fun x hx y hy hxy => hc.joined_of_restrict ((hc.eq_iff x hx y hy).1 hxy)) ha h
  exact hav.trans (hc.joined_of_restrict ((hc.eq_iff v hv b hb).1 hvb))

/-- **A forest contracts to a forest.** -/
theorem acyclic (hc : G.Contracts S φ) (hG : G.Acyclic) : (G.contract S φ).Acyclic := by
  intro f hf h
  obtain ⟨hfG, hfS⟩ := Finset.mem_sdiff.1 hf
  obtain ⟨h1, h2⟩ := hc.ends_mem f hfG
  -- `S` lies in `G` without `f`
  have hsub : ∀ {x y}, (G.restrict S).Joined x y → (G.eraseEdge f).Joined x y := fun h' =>
    h'.mono _ (fun g hg => Finset.mem_erase.2 ⟨fun hgf => hfS (hgf ▸ hg), hc.subset hg⟩)
      fun _ _ => rfl
  obtain ⟨v, hv, hvb, hav⟩ := Joined.of_mapVerts
    (G₀ := G.restrict ((G.edges \ S).erase f)) (G₁ := G.eraseEdge f) (S := G.verts)
    (fun e he => hc.ends_mem e (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase he)).1)
    (fun x y ⟨e, he, hxy⟩ => ⟨e, Finset.mem_erase.2 ⟨(Finset.mem_erase.1 he).1,
      (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase he)).1⟩, hxy⟩)
    (fun x hx y hy hxy => hsub ((hc.eq_iff x hx y hy).1 hxy)) h1 h
  exact hG f hfG (hav.trans (hsub ((hc.eq_iff v hv _ h2).1 hvb)))

/-- **A forest of edges `S` and a forest contraction give a forest.** For an edge `e` of `S`,
let `C` be the vertices that `S` without `e` joins to the first end `a` of `e`; the second end
`b` is not in `C`. A path of `G` without `e` from `a` to `b` leaves `C` for the last time by an
edge `f` that is not in `S`, and the rest of the path joins the ends of `f` in the contraction
without `f`. -/
theorem acyclic_of (hc : G.Contracts S φ) (hS : (G.restrict S).Acyclic)
    (h : (G.contract S φ).Acyclic) : G.Acyclic := by
  intro e he hpath
  by_cases heS : e ∉ S
  · -- an edge outside `S` maps to an edge of the contraction
    refine h e (Finset.mem_sdiff.2 ⟨he, heS⟩) ?_
    refine hpath.map φ fun g hg => ?_
    obtain ⟨hge, hgG⟩ := Finset.mem_erase.1 hg
    by_cases hgS : g ∈ S
    · have h1 := hc.eq_of_mem hgS
      change ((G.contract S φ).eraseEdge e).Joined (φ (G.ends g).1) (φ (G.ends g).2)
      rw [h1]
    · exact .single ⟨g, Finset.mem_erase.2 ⟨hge, Finset.mem_sdiff.2 ⟨hgG, hgS⟩⟩, Or.inl rfl⟩
  rw [not_not] at heS
  set a := (G.ends e).1
  set b := (G.ends e).2
  -- the vertices joined to `a` by `S` without `e`
  let C : V → Prop := fun z => ((G.restrict S).eraseEdge e).Joined a z
  have hCS : ∀ {z}, C z → (G.restrict S).Joined a z := fun hz =>
    hz.mono _ (Finset.erase_subset e S) fun _ _ => rfl
  have hbC : ¬ C b := hS e heS
  have ha : a ∈ G.verts := (hc.ends_mem e he).1
  have hφC : ∀ {z}, z ∈ G.verts → C z → φ z = φ a := fun hz hCz =>
    ((hc.eq_iff _ hz _ ha).2 (hCS hCz).symm)
  -- along the path: in `C`, or out of it since an edge `f ∉ S` from `x ∈ C` to `y`, with `y`
  -- joined to the current vertex in the contraction without `f`
  have key : ∀ z, (G.eraseEdge e).Joined a z → C z ∨ (¬ C z ∧ ∃ f ∈ G.edges, f ∉ S ∧
      ∃ x y, (G.ends f = (x, y) ∨ G.ends f = (y, x)) ∧ C x ∧
        ((G.contract S φ).eraseEdge f).Joined (φ y) (φ z)) := by
    intro z hz
    induction hz with
    | refl => exact Or.inl .refl
    | @tail z z' _ hzz' ih =>
      obtain ⟨g, hg, hgz⟩ := hzz'
      change G.ends g = (z, z') ∨ G.ends g = (z', z) at hgz
      obtain ⟨hge, hgG⟩ := Finset.mem_erase.1 hg
      by_cases hz' : C z'
      · exact Or.inl hz'
      refine Or.inr ⟨hz', ?_⟩
      rcases ih with hz | ⟨hzC, f, hf, hfS, x, y, hxy, hx, hyz⟩
      · -- the path leaves `C` along `g`, which is not in `S`
        have hgS : g ∉ S := fun hgS =>
          hz' (hz.tail ⟨g, Finset.mem_erase.2 ⟨hge, hgS⟩, hgz⟩)
        exact ⟨g, hgG, hgS, z, z', hgz, hz, .refl⟩
      · refine ⟨f, hf, hfS, x, y, hxy, hx, ?_⟩
        by_cases hgS : g ∈ S
        · have hzz : φ z = φ z' := by
            have h1 := hc.eq_of_mem hgS
            rcases hgz with h' | h' <;> rw [h'] at h1
            · exact h1
            · exact h1.symm
          rw [← hzz]
          exact hyz
        · -- `g` is not `f`: an end of `f` lies in `C`, and neither end of `g` does
          have hgf : g ≠ f := by
            rintro rfl
            have hxg : x = z ∨ x = z' := by
              rcases hxy with h' | h' <;> rcases hgz with h'' | h'' <;> rw [h''] at h' <;>
                simp only [Prod.mk.injEq] at h' <;> tauto
            rcases hxg with rfl | rfl
            · exact hzC hx
            · exact hz' hx
          refine hyz.tail ⟨g, Finset.mem_erase.2 ⟨hgf, Finset.mem_sdiff.2 ⟨hgG, hgS⟩⟩, ?_⟩
          rcases hgz with h' | h'
          · exact Or.inl (by simp [h'])
          · exact Or.inr (by simp [h'])
  rcases key b hpath with hb | ⟨-, f, hf, hfS, x, y, hxy, hx, hyb⟩
  · exact hbC hb
  have hfmem := hc.ends_mem f hf
  have hxV : x ∈ G.verts := by
    rcases hxy with h' | h' <;> rw [h'] at hfmem
    exacts [hfmem.1, hfmem.2]
  have hb' : φ b = φ a :=
    ((hc.eq_iff _ ha _ (hc.ends_mem e he).2).2 (.single ⟨e, heS, Or.inl rfl⟩)).symm
  have hyx : ((G.contract S φ).eraseEdge f).Joined (φ y) (φ x) := by
    rw [hφC hxV hx, ← hb']
    exact hyb
  refine h f (Finset.mem_sdiff.2 ⟨hf, hfS⟩) ?_
  simp only [contract_ends]
  rcases hxy with h' | h' <;> rw [h']
  · exact hyx.symm
  · exact hyx

/-- **When the edges `S` form a forest, `G` is a forest exactly when its contraction is one.** -/
theorem acyclic_iff (hc : G.Contracts S φ) (hS : (G.restrict S).Acyclic) :
    G.Acyclic ↔ (G.contract S φ).Acyclic :=
  ⟨hc.acyclic, hc.acyclic_of hS⟩

end Contracts

end Multigraph

end TranscendentalSyntax.Graphs
