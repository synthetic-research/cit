import Contraction.SeriesAtOneWireClass

/-!
# Open wire paths

A snake diagram is an open path of four wire families, with three
internal cuts. Derive its contraction from the certified identity
wire theorem and staging, not from compact-closed coherence.
The lemmas below concern a common alphabet with distinct tags.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne
namespace Tagged

universe v
variable {B : Type v}

/-- A wire family avoids a third, distinct tag. -/
theorem wire_avoids (X : SignedInterface B) {i j k : ℕ}
    (hik : i ≠ k) (hjk : j ≠ k) :
    AvoidsSelection (wireSeries X i j) (fun s => s ∈ (X.tagged k).ports) :=
  SignedInterface.program_avoids
    (SignedInterface.tagged_disjoint X X hik)
    (SignedInterface.tagged_disjoint X X hjk) (wireProgram X i j)

/-- The sum of two families avoids a cut if both families do. -/
theorem wirePath_add_avoids (S T : SeriesAtOne (ℕ × B)) (A : (ℕ × B) → Prop)
    (hS : AvoidsSelection S A) (hT : AvoidsSelection T A) :
    AvoidsSelection (S + T) A :=
  fun C hC a ha =>
    (signedSupport_add S T (fun s _ => ¬ A s) (fun s _ => ¬ A s) hS hT C hC a ha).elim id id

/-- A two-edge open path collapses to one wire, with its exact
coefficient. This is the existing wire identity theorem applied
to a wire programme, rather than a new enumeration of classes. -/
theorem execute_wire_path_two [DecidableEq B] (X : SignedInterface B)
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    execute (wireSeries X i j + wireSeries X j k)
      (fun s => s ∈ (X.tagged j).ports) = wireSeries X i k := by
  rw [show wireSeries X i j = (wireProgram X i j).1 from rfl,
    execute_wire_input X X hij hjk hik (wireProgram X i j)]
  change portSeries (tagPerm (Equiv.swap j k)) (wireSeries X i j) = _
  rw [wireSeries_transport, Equiv.swap_apply_of_ne_of_ne hij hik,
    Equiv.swap_apply_left]

/-- Collapse three edges through two internal cuts. The final
edge avoids the first cut, so staging applies to the exact sum. -/
theorem execute_wire_path_three [DecidableEq B] (X : SignedInterface B)
    {i j k l : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    execute ((wireSeries X i j + wireSeries X j k) + wireSeries X k l)
      (fun s => s ∈ (X.tagged j).ports ∨ s ∈ (X.tagged k).ports) =
    wireSeries X i l := by
  calc
    _ = execute (wireSeries X k l +
        execute (wireSeries X i j + wireSeries X j k)
          (fun s => s ∈ (X.tagged j).ports))
        (fun s => s ∈ (X.tagged k).ports) := by
      rw [execute_staging_union _ _ _ _ (wire_avoids X hjk.symm hjl.symm)]
      rw [add_comm (wireSeries X k l)]
    _ = _ := by
      rw [execute_wire_path_two X hij hjk hik,
        add_comm (wireSeries X k l),
        execute_wire_path_two X hik hkl hil]

/-- The canonical four-edge path, with no closed component,
collapses to the ordinary wire family. No quotient of scalar
coefficients or compactness axiom is involved. -/
theorem execute_wire_path_four [DecidableEq B] (X : SignedInterface B) :
    execute (((wireSeries X 0 1 + wireSeries X 1 2) + wireSeries X 2 3) +
      wireSeries X 3 4)
      (fun s => (s ∈ (X.tagged 1).ports ∨ s ∈ (X.tagged 2).ports) ∨
        s ∈ (X.tagged 3).ports) = wireSeries X 0 4 := by
  have ha : AvoidsSelection (wireSeries X 3 4)
      (fun s => s ∈ (X.tagged 1).ports ∨ s ∈ (X.tagged 2).ports) := by
    intro C hC a ha h
    rcases h with h | h
    · exact wire_avoids X (i := 3) (j := 4) (k := 1)
        (by decide) (by decide) C hC a ha h
    · exact wire_avoids X (i := 3) (j := 4) (k := 2)
        (by decide) (by decide) C hC a ha h
  calc
    _ = execute (wireSeries X 3 4 +
        execute ((wireSeries X 0 1 + wireSeries X 1 2) + wireSeries X 2 3)
          (fun s => s ∈ (X.tagged 1).ports ∨ s ∈ (X.tagged 2).ports))
        (fun s => s ∈ (X.tagged 3).ports) := by
      rw [execute_staging_union _ _ _ _ ha, add_comm (wireSeries X 3 4)]
    _ = _ := by
      rw [execute_wire_path_three X (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
        add_comm (wireSeries X 3 4),
        execute_wire_path_two X (by decide) (by decide) (by decide)]

/-- The same path theorem in any injectively relabelled finite
layout, expressed using an ambient permutation. The internal
cut is transported along precisely that permutation. -/
theorem execute_wire_path_four_transport [DecidableEq B]
    (X : SignedInterface B) (p : Equiv.Perm (ℕ × B)) :
    execute (((portSeries p (wireSeries X 0 1) + portSeries p (wireSeries X 1 2)) +
      portSeries p (wireSeries X 2 3)) + portSeries p (wireSeries X 3 4))
      (fun s => (p.symm s ∈ (X.tagged 1).ports ∨ p.symm s ∈ (X.tagged 2).ports) ∨
        p.symm s ∈ (X.tagged 3).ports) = portSeries p (wireSeries X 0 4) := by
  rw [← portSeries_add, ← portSeries_add, ← portSeries_add,
    execute_port p _ (fun s => (s ∈ (X.tagged 1).ports ∨ s ∈ (X.tagged 2).ports) ∨ s ∈ (X.tagged 3).ports),
    execute_wire_path_four]


/-- A finite injective layout of n copies extends to an ambient
head permutation on the relevant port set. The embedding need
not be onto the ambient alphabet. -/
theorem exists_layout_perm (X : SignedInterface B) {n : ℕ}
    (g : (Fin n × B) ↪ (ℕ × B)) :
    ∃ p : Equiv.Perm (ℕ × B),
      ∀ (k : Fin n) (b : {b // b ∈ X.ports}), p (k.1,b.1) = g (k,b.1) := by
  classical
  let U := (Finset.range n).product X.ports
  let f : ℕ × B → ℕ × B := fun s =>
    if h : s.1 < n then g (⟨s.1,h⟩,s.2) else s
  have hf : Set.InjOn f U := by
    intro s hs t ht he
    have hs' : s.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hs).1
    have ht' : t.1 < n := Finset.mem_range.1 (Finset.mem_product.1 ht).1
    have he' : g (⟨s.1,hs'⟩,s.2) = g (⟨t.1,ht'⟩,t.2) := by
      simpa only [f,dite_eq_left hs',dite_eq_left ht'] using he
    have hh := g.injective he'
    exact Prod.ext (congrArg (fun x : Fin n × B => x.1.1) hh)
      (congrArg (fun x : Fin n × B => x.2) hh)
  obtain ⟨p,hp,_⟩ := exists_portPerm_extend
    (S := U) (V := U ∪ U.image f) (f := f) Finset.subset_union_left
    (fun s hs => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)) hf
  refine ⟨p,?_⟩
  intro k b
  have hk : (k.1,b.1) ∈ U :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 k.2,b.2⟩
  rw [hp _ hk]
  change (if h : k.1 < n then g (⟨k.1,h⟩,b.1) else (k.1,b.1)) = _
  rw [dite_eq_left k.2]

/-- The wire at two arbitrary positions in an injective layout. -/
def layoutClause (X : SignedInterface B) {n : ℕ}
    (g : (Fin n × B) ↪ (ℕ × B)) (i j : Fin n) (b : {b // b ∈ X.ports}) :
    Clause (ℕ × B) :=
  [.literal ⟨(X.sign b).flip,g (i,b.1),.var 0⟩,
   .literal ⟨X.sign b,g (j,b.1),.var 0⟩]

noncomputable def layoutSeries (X : SignedInterface B) {n : ℕ}
    (g : (Fin n × B) ↪ (ℕ × B)) (i j : Fin n) :
    SeriesAtOne (ℕ × B) :=
  present (layoutClause X g i j) (fun _ => 1)

theorem layoutSeries_transport (X : SignedInterface B) {n : ℕ}
    (g : (Fin n × B) ↪ (ℕ × B)) (p : Equiv.Perm (ℕ × B))
    (hp : ∀ (k : Fin n) (b : {b // b ∈ X.ports}), p (k.1,b.1) = g (k,b.1))
    (i j : Fin n) :
    portSeries p (wireSeries X i.1 j.1) = layoutSeries X g i j := by
  unfold wireSeries layoutSeries
  rw [← present_port]
  have he : portClause p ∘ wireClause X i.1 j.1 = layoutClause X g i j := by
    funext b
    simp only [Function.comp_apply, wireClause, layoutClause, portClause,
      List.map_cons, List.map_nil, portItem, portLiteral, hp i b, hp j b]
  rw [he]

/-- Cut membership is exactly the corresponding original port
family in the layout, not a larger range of unused heads. -/
theorem layout_cut (X : SignedInterface B) {n : ℕ}
    (g : (Fin n × B) ↪ (ℕ × B)) (p : Equiv.Perm (ℕ × B))
    (hp : ∀ (k : Fin n) (b : {b // b ∈ X.ports}), p (k.1,b.1) = g (k,b.1))
    (j : Fin n) (s : ℕ × B) :
    p.symm s ∈ (X.tagged j.1).ports ↔ ∃ b : {b // b ∈ X.ports}, g (j,b.1) = s := by
  constructor
  · intro hs
    obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports X j.1 _).1 hs
    let b : {b // b ∈ X.ports} := ⟨(p.symm s).2,hb⟩
    have he : p.symm s = (j.1,b.1) := Prod.ext ht rfl
    refine ⟨b,?_⟩
    rw [← hp j b, ← he, p.apply_symm_apply]
  · rintro ⟨b,hb⟩
    have he : p.symm s = (j.1,b.1) := by
      rw [← hb, ← hp j b, p.symm_apply_apply]
    rw [he]
    exact (SignedInterface.mem_tagged_ports X j.1 _).2 ⟨rfl,b.2⟩

/-- Four-edge contraction in an arbitrary injective five-position
layout. In particular the three internal positions may be nested
tensor coordinates rather than separate outer tags. -/
theorem execute_layout_path_four [DecidableEq B] (X : SignedInterface B)
    (g : (Fin 5 × B) ↪ (ℕ × B)) :
    execute (((layoutSeries X g 0 1 + layoutSeries X g 1 2) +
      layoutSeries X g 2 3) + layoutSeries X g 3 4)
      (fun s =>
        ((∃ b : {b // b ∈ X.ports}, g (1,b.1) = s) ∨
         (∃ b : {b // b ∈ X.ports}, g (2,b.1) = s)) ∨
         (∃ b : {b // b ∈ X.ports}, g (3,b.1) = s)) =
      layoutSeries X g 0 4 := by
  obtain ⟨p,hp⟩ := exists_layout_perm X g
  have h := execute_wire_path_four_transport X p
  have h01 := layoutSeries_transport X g p hp 0 1
  have h12 := layoutSeries_transport X g p hp 1 2
  have h23 := layoutSeries_transport X g p hp 2 3
  have h34 := layoutSeries_transport X g p hp 3 4
  have h04 := layoutSeries_transport X g p hp 0 4
  change portSeries p (wireSeries X 0 1) = _ at h01
  change portSeries p (wireSeries X 1 2) = _ at h12
  change portSeries p (wireSeries X 2 3) = _ at h23
  change portSeries p (wireSeries X 3 4) = _ at h34
  change portSeries p (wireSeries X 0 4) = _ at h04
  rw [h01,h12,h23,h34,h04] at h
  have hcut :
      (fun s => (p.symm s ∈ (X.tagged 1).ports ∨ p.symm s ∈ (X.tagged 2).ports) ∨
        p.symm s ∈ (X.tagged 3).ports) =
      (fun s =>
        ((∃ b : {b // b ∈ X.ports}, g (1,b.1) = s) ∨
         (∃ b : {b // b ∈ X.ports}, g (2,b.1) = s)) ∨
         (∃ b : {b // b ∈ X.ports}, g (3,b.1) = s)) := by
    funext s
    apply propext
    have h1 := layout_cut X g p hp 1 s
    have h2 := layout_cut X g p hp 2 s
    have h3 := layout_cut X g p hp 3 s
    change p.symm s ∈ (X.tagged 1).ports ↔ _ at h1
    change p.symm s ∈ (X.tagged 2).ports ↔ _ at h2
    change p.symm s ∈ (X.tagged 3).ports ↔ _ at h3
    rw [h1,h2,h3]
  rw [hcut] at h
  exact h


end Tagged
end SeriesAtOne
end Contraction
