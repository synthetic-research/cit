import Contraction.SeriesAtOneSupport

/-!
# Finite signed interfaces and local programme composition

This file formalizes the typing of composition in a common alphabet
with pairwise disjoint interfaces. It is not yet a Category instance:
fresh-copy transport and the wire identity law are separate obligations.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe v

/-- A finite set of ports, with exactly one sign at each port. -/
structure SignedInterface (Symbol : Type v) where
  ports : Finset Symbol
  sign : {s // s ∈ ports} → Sign

namespace SignedInterface

variable {Symbol : Type v}

def Allows (X : SignedInterface Symbol) (s : Symbol) (p : Sign) : Prop :=
  ∃ h : s ∈ X.ports, X.sign ⟨s, h⟩ = p

def dual (X : SignedInterface Symbol) : SignedInterface Symbol :=
  ⟨X.ports, fun s => (X.sign s).flip⟩

def empty : SignedInterface Symbol :=
  ⟨∅, fun s => False.elim (Finset.notMem_empty _ s.2)⟩

theorem dual_dual (X : SignedInterface Symbol) : X.dual.dual = X := by
  cases X with
  | mk ports sign =>
    change SignedInterface.mk ports (fun s => (sign s).flip.flip) =
      SignedInterface.mk ports sign
    congr
    funext s
    exact Sign.flip_flip _

def HomBound (X Y : SignedInterface Symbol) (s : Symbol) (p : Sign) : Prop :=
  X.dual.Allows s p ∨ Y.Allows s p

theorem allows_mem {X : SignedInterface Symbol} {s : Symbol} {p : Sign}
    (h : X.Allows s p) : s ∈ X.ports := h.choose

theorem dual_allows_mem {X : SignedInterface Symbol} {s : Symbol} {p : Sign}
    (h : X.dual.Allows s p) : s ∈ X.ports := h.choose

/-- A typed programme in a fixed alphabet. In local composition we
require distinct interfaces to have disjoint port sets. -/
def Program (X Y : SignedInterface Symbol) :=
  {S : SeriesAtOne Symbol // SignedSupport S (HomBound X Y)}

theorem program_avoids {X Y Z : SignedInterface Symbol}
    (hXZ : Disjoint X.ports Z.ports) (hYZ : Disjoint Y.ports Z.ports)
    (F : Program X Y) :
    AvoidsSelection F.1 (fun s => s ∈ Z.ports) := by
  intro C h a ha hz
  rcases F.2 C h a ha with hx | hy
  · exact Finset.disjoint_left.1 hXZ (dual_allows_mem hx) hz
  · exact Finset.disjoint_left.1 hYZ (allows_mem hy) hz

/-- Cutting the common interface leaves only permitted external
signed symbols. The result is typed before asserting any category law. -/
theorem comp_support [DecidableEq Symbol] {X Y Z : SignedInterface Symbol}
    (F : Program X Y) (G : Program Y Z) :
    SignedSupport (execute (F.1 + G.1) (fun s => s ∈ Y.ports)) (HomBound X Z) := by
  intro C h a ha
  have hsum := signedSupport_add F.1 G.1 (HomBound X Y) (HomBound Y Z) F.2 G.2
  have hres := execute_signedSupport (F.1 + G.1) (fun s => s ∈ Y.ports) _ hsum C h a ha
  rcases hres.1 with (hx | hy) | (hy | hz)
  · exact Or.inl hx
  · exact False.elim (hres.2 (allows_mem hy))
  · exact False.elim (hres.2 (dual_allows_mem hy))
  · exact Or.inr hz

noncomputable def comp [DecidableEq Symbol] {X Y Z : SignedInterface Symbol}
    (F : Program X Y) (G : Program Y Z) : Program X Z :=
  ⟨execute (F.1 + G.1) (fun s => s ∈ Y.ports), comp_support F G⟩

/-- Local composition is associative when the outer programmes do
not use the other cut interface. This is implied by pairwise fresh
copies of all four interfaces. -/
theorem comp_assoc [DecidableEq Symbol] {X Y Z W : SignedInterface Symbol}
    (F : Program X Y) (G : Program Y Z) (K : Program Z W)
    (hXZ : Disjoint X.ports Z.ports) (hYZ : Disjoint Y.ports Z.ports)
    (hWY : Disjoint W.ports Y.ports) :
    comp (comp F G) K = comp F (comp G K) := by
  apply Subtype.ext
  exact execute_comp_assoc F.1 G.1 K.1 (fun s => s ∈ Y.ports)
    (fun s => s ∈ Z.ports) (program_avoids hXZ hYZ F)
    (program_avoids hYZ.symm hWY K)

end SignedInterface

end SeriesAtOne
end Contraction
