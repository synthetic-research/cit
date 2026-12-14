import Contraction.SeriesAtOneWireClass
import Contraction.SeriesAtOneIndependent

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
    (signedSupport_add S T _ _ hS hT C hC a ha).elim id id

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
    execute_port, execute_wire_path_four]

end Tagged
end SeriesAtOne
end Contraction
