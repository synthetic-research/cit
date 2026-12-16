import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022

/-!
# Diagrams without edges and closed diagrams, in ES2022's words

The audit computes some executions directly on ES2022's diagrams (`Sources/ES2022`), for selections
that are not closed under `op`, where `Sources/Correspondence` does not apply. This module proves
the facts those computations use.

* **No dual rays.** When no two rays of `Φ` are dual for `A` (`NoDual`), `D[Φ; A]` has no edge, so
  every diagram has no edge and one vertex (`Diagram.edgeCount_eq_zero`,
  `Diagram.vertexCount_eq_one`); the diagram of one star (`Diagram.single`) is correct and
  saturated (`Diagram.single_correct`, `Diagram.single_saturated`); and each star of `Ex_A(Φ)` is
  as long as a star of `Φ` (`length_ex_of_noDual`).
* **Actualisations are instances.** Each ray of an actualisation is an instance of a ray of `Φ`
  (`Diagram.exists_ray_of_mem_actualisationWith`); since duality descends from instances
  (`Dual.of_subst`, the paper's Fact 2.3, `fact:F1`, F31), no two rays of `Ex_A(Φ)` are dual for
  `B` when no two rays of `Φ` are (`NoDual.ex`).
* **Closed diagrams.** A diagram whose every ray is linked (ES2022, Notation 2.18: closed) is
  saturated among the ray-injective diagrams of `Sources/ES2022` (`Diagram.saturated_of_closed`):
  an extension can add no vertex, since a new vertex would be joined through an edge at a port
  that already carries one. Its actualisation is the empty star
  (`Diagram.actualisation_eq_nil_of_closed`).
* **Isomorphic diagrams** have variant actualisations
  (`Diagram.actualisation_variant_of_isomorphic`), so the star of a class is a variant of the
  actualisation of each of its diagrams (`Execution.actualisation_mk_variant`).
-/

namespace TranscendentalSyntax

namespace ES2022

universe u v

variable {Symbol : Type u} {ι : Type v} {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}

/-- No two rays of `Φ` are dual for `A`: the dependency graph `D[Φ; A]` has no edge. -/
def NoDual (Φ : ι → Star Symbol) (A : Colour Symbol → Prop) : Prop :=
  ∀ i j i' j', ¬ DependencyEdge Φ A i j i' j'

theorem Ray.subst_subst (σ ψ : Nat → Term Symbol) (r : Ray Symbol) :
    (r.subst σ).subst ψ = r.subst fun x => (σ x).subst ψ := by
  cases r <;> simp [Ray.subst, Term.subst_comp]

private theorem length_filterMap_of_isSome {α β : Type _} {f : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    rw [List.filterMap_cons, hy, List.length_cons, List.length_cons,
      length_filterMap_of_isSome fun z hz => h z (List.mem_cons_of_mem _ hz)]

namespace Diagram

/-! ## Diagrams without edges -/

theorem joined_eq_of_edgeCount_eq_zero {n m : Nat} {ends : Fin m → Port n × Port n} (hm : m = 0)
    {v w : Fin n} (h : Joined ends v w) : v = w := by
  induction h with
  | refl => rfl
  | step e => exact absurd e.isLt (by omega)

/-- With no dual rays, a diagram has no edge. -/
theorem edgeCount_eq_zero (h : NoDual Φ A) (δ : Diagram Φ A) : δ.edgeCount = 0 :=
  Classical.byContradiction fun hne =>
    h _ _ _ _ (δ.dependency ⟨0, Nat.pos_of_ne_zero hne⟩)

/-- With no dual rays, a diagram has one vertex. -/
theorem vertexCount_eq_one (h : NoDual Φ A) (δ : Diagram Φ A) : δ.vertexCount = 1 := by
  have hpos := δ.nonempty
  refine Classical.byContradiction fun hne => ?_
  have h01 := joined_eq_of_edgeCount_eq_zero (edgeCount_eq_zero h δ)
    (δ.connected ⟨0, hpos⟩ ⟨1, by omega⟩)
  exact absurd (congrArg Fin.val h01) (by simp)

/-- The diagram of one star, with no edge. -/
def single (Φ : ι → Star Symbol) (A : Colour Symbol → Prop) (i : ι) : Diagram Φ A where
  vertexCount := 1
  edgeCount := 0
  star _ := i
  ends e := e.elim0
  dependency e := e.elim0
  nonempty := Nat.one_pos
  connected v w := by
    have hvw : v = w := Fin.ext (by omega)
    rw [hvw]
    exact .refl w
  rayInjective e := e.elim0

theorem single_correct (i : ι) : (single Φ A i).Correct :=
  ⟨Term.var, fun _ he => by
    unfold problem at he
    simp [single] at he⟩

/-- With no dual rays, the diagram of one star is saturated. -/
theorem single_saturated (h : NoDual Φ A) (i : ι) : (single Φ A i).Saturated := by
  rintro δ ⟨φ⟩
  have hv := vertexCount_eq_one h δ
  have he := edgeCount_eq_zero h δ
  refine ⟨{ vertex := fun _ => ⟨0, Nat.one_pos⟩
            edge := fun e => absurd e.isLt (by omega)
            vertex_injective := fun v w _ => Fin.ext (by omega)
            edge_injective := fun e => absurd e.isLt (by omega)
            star := fun v => ?_
            ends := fun e => absurd e.isLt (by omega) }⟩
  have hv0 : v = φ.vertex ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
  rw [hv0, φ.star]

/-! ## Ports and the length of actualisations -/

theorem mem_ports {δ : Diagram Φ A} {p : Port δ.vertexCount} (hp : p ∈ δ.ports) :
    p.position < (Φ (δ.star p.vertex)).length := by
  unfold ports at hp
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  exact List.mem_range.mp hj

theorem ray_isSome_of_mem_ports {δ : Diagram Φ A} {p : Port δ.vertexCount} (hp : p ∈ δ.ports) :
    (δ.ray p).isSome := by
  unfold ray
  rw [List.getElem?_eq_getElem (mem_ports hp)]
  rfl

theorem length_ports (δ : Diagram Φ A) :
    δ.ports.length = ((List.finRange δ.vertexCount).map fun v => (Φ (δ.star v)).length).sum := by
  unfold ports
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [List.length_map, List.length_range]

theorem freePorts_eq_ports {δ : Diagram Φ A} (h : δ.edgeCount = 0) : δ.freePorts = δ.ports := by
  unfold freePorts
  rw [List.filter_eq_self]
  intro p _
  exact decide_eq_true fun e => absurd e.isLt (by omega)

theorem length_actualisationWith (δ : Diagram Φ A) (ψ : Nat → Term Symbol) :
    (δ.actualisationWith ψ).length = δ.freePorts.length := by
  unfold actualisationWith
  apply length_filterMap_of_isSome
  intro p hp
  have hp' : p ∈ δ.ports := (List.mem_filter.mp hp).1
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (ray_isSome_of_mem_ports hp')
  rw [hr]
  rfl

private theorem sum_finRange_of_eq_one {n : Nat} (hn : n = 1) (g : Fin n → Nat) :
    ((List.finRange n).map g).sum = g ⟨0, by omega⟩ := by
  subst hn
  rfl

/-- The actualisation of a diagram with one vertex and no edge is as long as its star. -/
theorem length_actualisation_of_single_vertex [DecidableEq Symbol] {δ : Diagram Φ A}
    (he : δ.edgeCount = 0) (hv : δ.vertexCount = 1) :
    δ.actualisation.length = (Φ (δ.star ⟨0, by omega⟩)).length := by
  unfold actualisation
  rw [length_actualisationWith, freePorts_eq_ports he, length_ports,
    sum_finRange_of_eq_one hv]

/-! ## Actualisations are instances -/

/-- Each ray of an actualisation is an instance of a ray of the constellation. -/
theorem exists_ray_of_mem_actualisationWith {δ : Diagram Φ A} {ψ : Nat → Term Symbol}
    {r : Ray Symbol} (h : r ∈ δ.actualisationWith ψ) :
    ∃ (i : ι) (j : Nat) (r₀ : Ray Symbol) (σ : Nat → Term Symbol),
      (Φ i)[j]? = some r₀ ∧ r = r₀.subst σ := by
  unfold actualisationWith at h
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp h
  obtain ⟨r₀, hr₀, rfl⟩ := Option.map_eq_some_iff.mp hp
  refine ⟨δ.star p.vertex, p.position, r₀, fun x => (Term.var (slot p.vertex x)).subst ψ, hr₀, ?_⟩
  rw [Ray.rename, Ray.subst_subst]

/-! ## Closed diagrams -/

/-- A diagram whose every ray is linked has the empty star as actualisation. -/
theorem actualisationWith_eq_nil_of_closed {δ : Diagram Φ A}
    (hc : ∀ p : Port δ.vertexCount, δ.ray p ≠ none → ¬ δ.Free p) (ψ : Nat → Term Symbol) :
    δ.actualisationWith ψ = [] := by
  unfold actualisationWith
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  have hfree : δ.Free p := of_decide_eq_true (List.mem_filter.mp hp).2
  have hnone : δ.ray p = none := Classical.byContradiction fun hne => hc p hne hfree
  rw [hnone]
  rfl

theorem actualisation_eq_nil_of_closed [DecidableEq Symbol] {δ : Diagram Φ A}
    (hc : ∀ p : Port δ.vertexCount, δ.ray p ≠ none → ¬ δ.Free p) : δ.actualisation = [] :=
  actualisationWith_eq_nil_of_closed hc _

/-- **A closed diagram is saturated.** Every diagram that extends it is extended by it: an edge of
the extension at the image of a vertex is the image of an edge, since the port it uses carries
an edge already, and connectedness then puts every vertex and every edge in the image. -/
theorem saturated_of_closed {δ : Diagram Φ A}
    (hc : ∀ p : Port δ.vertexCount, δ.ray p ≠ none → ¬ δ.Free p) : δ.Saturated := by
  rintro δ' ⟨φ⟩
  -- an edge of `δ′` with an end at the image of a vertex is the image of an edge
  have key : ∀ (e' : Fin δ'.edgeCount) (q : Port δ'.vertexCount) (v : Fin δ.vertexCount),
      ((δ'.ends e').1 = q ∨ (δ'.ends e').2 = q) → q.vertex = φ.vertex v →
        ∃ d, φ.edge d = e' := by
    intro e' q v hq hv
    have hq' : q = Port.map φ.vertex ⟨v, q.position⟩ := by
      cases q
      simp only [Port.map, Port.mk.injEq, and_true]
      exact hv
    have hray : δ.ray ⟨v, q.position⟩ ≠ none := by
      obtain ⟨r, r', h₁, h₂, -⟩ := δ'.dual_ends e'
      have hq'' : δ'.ray q ≠ none := by
        rcases hq with hq | hq
        · rw [← hq, h₁]
          exact Option.some_ne_none r
        · rw [← hq, h₂]
          exact Option.some_ne_none r'
      unfold ray at hq'' ⊢
      rw [hv, φ.star] at hq''
      exact hq''
    obtain ⟨d, hd⟩ : ∃ d, (δ.ends d).1 = ⟨v, q.position⟩ ∨ (δ.ends d).2 = ⟨v, q.position⟩ := by
      refine Classical.byContradiction fun hne => hc _ hray fun e => ⟨fun h => ?_, fun h => ?_⟩
      · exact hne ⟨e, Or.inl h⟩
      · exact hne ⟨e, Or.inr h⟩
    refine ⟨d, δ'.rayInjective (φ.edge d) e' q ?_ hq⟩
    rcases φ.ends d with h | h <;> rcases hd with hd | hd
    · exact Or.inl (by rw [h, mapEnds, hd, ← hq'])
    · exact Or.inr (by rw [h, mapEnds, hd, ← hq'])
    · exact Or.inr (by rw [h, mapEnds, hd, ← hq'])
    · exact Or.inl (by rw [h, mapEnds, hd, ← hq'])
  -- every vertex of `δ′` is in the image
  have himg : ∀ u w : Fin δ'.vertexCount, Joined δ'.ends u w → (∃ v, φ.vertex v = u) →
      ∃ v, φ.vertex v = w := by
    intro u w hj
    induction hj with
    | refl => exact id
    | step e _ hends ih =>
      intro hu
      obtain ⟨v, hv⟩ := ih hu
      rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨d, rfl⟩ := key e _ v (Or.inl rfl) (h₁.trans hv.symm)
        rcases φ.ends d with h | h
        · exact ⟨(δ.ends d).2.vertex, by rw [← h₂, h]; rfl⟩
        · exact ⟨(δ.ends d).1.vertex, by rw [← h₂, h]; rfl⟩
      · obtain ⟨d, rfl⟩ := key e _ v (Or.inr rfl) (h₂.trans hv.symm)
        rcases φ.ends d with h | h
        · exact ⟨(δ.ends d).1.vertex, by rw [← h₁, h]; rfl⟩
        · exact ⟨(δ.ends d).2.vertex, by rw [← h₁, h]; rfl⟩
  have hv : ∀ w, ∃ v, φ.vertex v = w := fun w =>
    himg _ w (δ'.connected (φ.vertex ⟨0, δ.nonempty⟩) w) ⟨_, rfl⟩
  have he : ∀ e', ∃ d, φ.edge d = e' := by
    intro e'
    obtain ⟨v, hv'⟩ := hv (δ'.ends e').1.vertex
    exact key e' _ v (Or.inl rfl) hv'.symm
  exact ⟨φ.inverse hv he⟩

/-! ## Isomorphic diagrams -/

/-- Isomorphic diagrams have variant actualisations. -/
theorem actualisation_variant_of_isomorphic [DecidableEq Symbol] {δ δ' : Diagram Φ A}
    (h : Isomorphic δ δ') :
    Clause.Variant (δ.actualisation.map Ray.toItem) (δ'.actualisation.map Ray.toItem) := by
  obtain ⟨φ⟩ := h
  exact (actualisation_variant δ).trans
    ((φ.toInteraction.resolvent_variant (programme Φ)).trans (actualisation_variant δ').symm)

end Diagram

/-- The star of a class is a variant of the actualisation of each of its diagrams. -/
theorem Execution.actualisation_mk_variant [DecidableEq Symbol] (δ : Diagram Φ A)
    (h : δ.Correct ∧ δ.Saturated) :
    Clause.Variant ((Execution.actualisation Φ A (Execution.mk Φ A δ h)).map Ray.toItem)
      (δ.actualisation.map Ray.toItem) :=
  (Diagram.actualisation_variant_of_isomorphic
    (Execution.isomorphic_representative Φ A δ h)).symm

/-! ## Executions without dual rays -/

/-- Each ray of a star of `Ex_A(Φ)` is an instance of a ray of `Φ`. -/
theorem exists_ray_of_mem_ex [DecidableEq Symbol] {κ : Execution Φ A} {r : Ray Symbol}
    (h : r ∈ ex Φ A κ) :
    ∃ (i : ι) (j : Nat) (r₀ : Ray Symbol) (σ : Nat → Term Symbol),
      (Φ i)[j]? = some r₀ ∧ r = r₀.subst σ :=
  Diagram.exists_ray_of_mem_actualisationWith h

/-- **No dual rays survive execution**: if no two rays of `Φ` are dual for `B`, no two rays of
`Ex_A(Φ)` are. -/
theorem NoDual.ex [DecidableEq Symbol] {B : Colour Symbol → Prop} (hB : NoDual Φ B)
    (A : Colour Symbol → Prop) : NoDual (ex Φ A) B := by
  rintro κ j κ' j' ⟨r, r', hr, hr', hd⟩
  obtain ⟨i₁, j₁, r₁, σ₁, h₁, rfl⟩ := exists_ray_of_mem_ex (List.mem_of_getElem? hr)
  obtain ⟨i₂, j₂, r₂, σ₂, h₂, rfl⟩ := exists_ray_of_mem_ex (List.mem_of_getElem? hr')
  exact hB i₁ j₁ i₂ j₂ ⟨r₁, r₂, h₁, h₂, Dual.of_subst hd⟩

/-- With no dual rays, each star of `Ex_A(Φ)` is as long as a star of `Φ`. -/
theorem length_ex_of_noDual [DecidableEq Symbol] (h : NoDual Φ A) (κ : Execution Φ A) :
    ∃ i, (ex Φ A κ).length = (Φ i).length :=
  ⟨_, Diagram.length_actualisation_of_single_vertex
    (Diagram.edgeCount_eq_zero h (Execution.representative Φ A κ))
    (Diagram.vertexCount_eq_one h (Execution.representative Φ A κ))⟩

end ES2022

end TranscendentalSyntax
