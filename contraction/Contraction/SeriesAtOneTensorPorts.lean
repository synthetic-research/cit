import Contraction.SeriesAtOneCategory
import Contraction.SeriesAtOnePorts

/-!
# Disjoint port encodings for tensor

A tensor needs two disjoint copies inside the object alphabet.
We do not assume that an arbitrary alphabet has this property.
The concrete infinite alphabet Nat × Base admits even/odd copies.
All relabelling below concerns literal heads, not term symbols.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne

universe v
variable {B : Type v}

/-- Rename finite signed ports along an embedding. -/
noncomputable def SignedInterface.mapPorts (e : B ↪ B) (X : SignedInterface B) :
    SignedInterface B where
  ports := X.ports.map e
  sign := fun s =>
    X.sign ⟨Classical.choose (Finset.mem_map.1 s.2),
      (Classical.choose_spec (Finset.mem_map.1 s.2)).1⟩

theorem SignedInterface.mapPorts_sign (e : B ↪ B) (X : SignedInterface B)
    (b : B) (hb : b ∈ X.ports) (he : e b ∈ (X.mapPorts e).ports) :
    (X.mapPorts e).sign ⟨e b, he⟩ = X.sign ⟨b, hb⟩ := by
  change X.sign ⟨Classical.choose (Finset.mem_map.1 he), _⟩ = _
  apply congrArg X.sign
  apply Subtype.ext
  exact e.injective (Classical.choose_spec (Finset.mem_map.1 he)).2

theorem SignedInterface.mapPorts_allows (e : B ↪ B) (X : SignedInterface B)
    (s : B) (t : Sign) :
    (X.mapPorts e).Allows s t ↔ ∃ b, e b = s ∧ X.Allows b t := by
  constructor
  · rintro ⟨hs, hsign⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hs
    exact ⟨b, rfl, hb, (X.mapPorts_sign e b hb hs).symm.trans hsign⟩
  · rintro ⟨b, rfl, hb, hsign⟩
    have hs : e b ∈ (X.mapPorts e).ports := Finset.mem_map.2 ⟨b, hb, rfl⟩
    exact ⟨hs, (X.mapPorts_sign e b hb hs).trans hsign⟩

/-- Disjoint union, with no identification of overlapping ports.
The proof of disjointness is needed for its semantic laws. -/
def SignedInterface.disjointUnion [DecidableEq B] (X Y : SignedInterface B) :
    SignedInterface B where
  ports := X.ports ∪ Y.ports
  sign := fun s => if h : s.1 ∈ X.ports then X.sign ⟨s.1, h⟩ else
    Y.sign ⟨s.1, (Finset.mem_union.1 s.2).resolve_left h⟩

theorem SignedInterface.disjointUnion_allows [DecidableEq B] (X Y : SignedInterface B)
    (hXY : Disjoint X.ports Y.ports) (s : B) (t : Sign) :
    (X.disjointUnion Y).Allows s t ↔ X.Allows s t ∨ Y.Allows s t := by
  constructor
  · rintro ⟨hs, ht⟩
    by_cases hx : s ∈ X.ports
    · exact Or.inl ⟨hx, by simpa [disjointUnion, hx] using ht⟩
    · have hy : s ∈ Y.ports := (Finset.mem_union.1 hs).resolve_left hx
      exact Or.inr ⟨hy, by simpa [disjointUnion, hx] using ht⟩
  · rintro (⟨hx, ht⟩ | ⟨hy, ht⟩)
    · exact ⟨Finset.mem_union.2 (Or.inl hx), by simpa [disjointUnion, hx] using ht⟩
    · have hx : s ∉ X.ports := fun h => Finset.disjoint_left.1 hXY h hy
      exact ⟨Finset.mem_union.2 (Or.inr hy), by simpa [disjointUnion, hx] using ht⟩

/-- A base equipped with a choice of two disjoint copies. This is
explicit extra structure, not an axiom about arbitrary types. -/
structure TensorPorts (B : Type v) where
  left : B ↪ B
  right : B ↪ B
  separate : ∀ a b, left a ≠ right b

namespace TensorPorts

theorem disjoint (T : TensorPorts B) (X Y : SignedInterface B) :
    Disjoint (X.mapPorts T.left).ports (Y.mapPorts T.right).ports := by
  apply Finset.disjoint_left.2
  intro s hs ht
  obtain ⟨a, _, ha⟩ := Finset.mem_map.1 hs
  obtain ⟨b, _, hb⟩ := Finset.mem_map.1 ht
  exact T.separate a b (ha.trans hb.symm)

/-- Tensor object on the same base. Its two source copies are
disjoint even when X = Y. -/
noncomputable def tensorObj [DecidableEq B] (T : TensorPorts B)
    (X Y : SignedInterface B) : SignedInterface B :=
  (X.mapPorts T.left).disjointUnion (Y.mapPorts T.right)

theorem tensorObj_allows [DecidableEq B] (T : TensorPorts B)
    (X Y : SignedInterface B) (s : B) (t : Sign) :
    (T.tensorObj X Y).Allows s t ↔
      (∃ b, T.left b = s ∧ X.Allows b t) ∨
      (∃ b, T.right b = s ∧ Y.Allows b t) := by
  unfold tensorObj
  rw [SignedInterface.disjointUnion_allows _ _ (T.disjoint X Y),
    SignedInterface.mapPorts_allows, SignedInterface.mapPorts_allows]

/-- A concrete stable alphabet supporting arbitrarily nested tensor.
The object alphabet is Nat × B, and the ambient term alphabet of
Prog (Nat × B) stays Nat × (Nat × B). -/
def evenOdd : TensorPorts (ℕ × B) where
  left := ⟨fun s => (2 * s.1, s.2), by
    intro a b h
    apply Prod.ext
    · have he := congrArg Prod.fst h
      change 2 * a.1 = 2 * b.1 at he
      omega
    · exact congrArg Prod.snd h⟩
  right := ⟨fun s => (2 * s.1 + 1, s.2), by
    intro a b h
    apply Prod.ext
    · have he := congrArg Prod.fst h
      change 2 * a.1 + 1 = 2 * b.1 + 1 at he
      omega
    · exact congrArg Prod.snd h⟩
  separate := by
    intro a b h
    have he := congrArg Prod.fst h
    change 2 * a.1 = 2 * b.1 + 1 at he
    omega

end TensorPorts
end SeriesAtOne
end Contraction
