import Contraction.SeriesAtOneTensorPorts
import Contraction.SeriesAtOneIndependent

/-!
# Tensor interchange

In a common three-tag layout, the left and right components
avoid each other's intermediate interface. Weighted staging
therefore splits the joint cut, including scalar-only clauses.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne

universe v
variable {B : Type v}

namespace TensorPorts

/-- The cut of the tensor interface is the union of the two
actual mapped cuts, at any common outer tag. -/
theorem tensor_cut [DecidableEq B] (T : TensorPorts B)
    (Y W : SignedInterface B) (j : ℕ) :
    (fun s => s ∈ ((T.tensorObj Y W).tagged j).ports) =
      (fun s => s ∈ ((Y.mapPorts T.left).tagged j).ports ∨
        s ∈ ((W.mapPorts T.right).tagged j).ports) := by
  funext s
  apply propext
  rw [SignedInterface.mem_tagged_ports, SignedInterface.mem_tagged_ports,
    SignedInterface.mem_tagged_ports]
  change (s.1 = j ∧ s.2 ∈ (Y.mapPorts T.left).ports ∪ (W.mapPorts T.right).ports) ↔ _
  rw [Finset.mem_union, and_or_left]

/-- Disjoint base embeddings imply disjoint tagged port sets,
even if the outer tags coincide. -/
theorem mapped_tagged_disjoint (e f : B ↪ B)
    (hsep : ∀ a b, e a ≠ f b) (X Y : SignedInterface B) (i j : ℕ) :
    Disjoint ((X.mapPorts e).tagged i).ports ((Y.mapPorts f).tagged j).ports := by
  apply Finset.disjoint_left.2
  intro s hs ht
  obtain ⟨a, _, ha⟩ := Finset.mem_map.1
    ((SignedInterface.mem_tagged_ports (X.mapPorts e) i s).1 hs).2
  obtain ⟨b, _, hb⟩ := Finset.mem_map.1
    ((SignedInterface.mem_tagged_ports (Y.mapPorts f) j s).1 ht).2
  exact hsep a b (ha.trans hb.symm)

theorem mapped_avoids (e f : B ↪ B) (hsep : ∀ a b, e a ≠ f b)
    {X Y Z : SignedInterface B} {i j k : ℕ}
    (F : SignedInterface.Program ((X.mapPorts e).tagged i) ((Y.mapPorts e).tagged j)) :
    AvoidsSelection F.1 (fun s => s ∈ ((Z.mapPorts f).tagged k).ports) :=
  SignedInterface.program_avoids
    (mapped_tagged_disjoint e f hsep X Z i k)
    (mapped_tagged_disjoint e f hsep Y Z j k) F

/-- Avoidance is closed under addition, including extended
coefficients and overlapping residual configuration values. -/
theorem add_avoids (S T : SeriesAtOne (ℕ × B)) (A : (ℕ × B) → Prop)
    (hS : AvoidsSelection S A) (hT : AvoidsSelection T A) :
    AvoidsSelection (S + T) A :=
  fun C hC a ha => (signedSupport_add S T (fun s _ => ¬ A s)
    (fun s _ => ¬ A s) hS hT C hC a ha).elim id id

/-- Tensor preserves composition in the fixed-copy category. -/
theorem tensor_compose [DecidableEq B] (T : TensorPorts B)
    {X Y Z U V W : SignedInterface B}
    (F : Tagged.Arrow X Y) (G : Tagged.Arrow Y Z)
    (H : Tagged.Arrow U V) (K : Tagged.Arrow V W) :
    Tagged.compose (T.tensorArrow F H) (T.tensorArrow G K) =
      T.tensorArrow (Tagged.compose F G) (Tagged.compose H K) := by
  apply Subtype.ext
  let L := embedArrow T.left F
  let L' := Tagged.shiftRight (embedArrow T.left G)
  let R := embedArrow T.right H
  let R' := Tagged.shiftRight (embedArrow T.right K)
  let A := fun s => s ∈ ((Y.mapPorts T.left).tagged 1).ports
  let D := fun s => s ∈ ((V.mapPorts T.right).tagged 1).ports
  have hL : AvoidsSelection (L.1 + L'.1) D :=
    add_avoids _ _ _
      (mapped_avoids T.left T.right T.separate L)
      (mapped_avoids T.left T.right T.separate L')
  have hR : AvoidsSelection (R.1 + R'.1) A :=
    add_avoids _ _ _
      (mapped_avoids T.right T.left (fun a b h => T.separate b a h.symm) R)
      (mapped_avoids T.right T.left (fun a b h => T.separate b a h.symm) R')
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute ((L.1 + R.1) + portSeries (Tagged.tagPerm Tagged.stepPerm)
      ((embedArrow T.left G).1 + (embedArrow T.right K).1))
      (fun s => s ∈ ((T.tensorObj Y V).tagged 1).ports)) =
    (embedArrow T.left (Tagged.compose F G)).1 +
      (embedArrow T.right (Tagged.compose H K)).1
  rw [portSeries_add, tensor_cut]
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute ((L.1 + R.1) + (L'.1 + R'.1)) (fun s => A s ∨ D s)) = _
  rw [add_add_add_comm L.1 R.1 L'.1 R'.1,
    execute_independent _ _ A D hL hR, portSeries_add,
    embedArrow_compose, embedArrow_compose]
  rfl

end TensorPorts
end SeriesAtOne
end Contraction
