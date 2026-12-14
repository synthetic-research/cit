import Contraction.SeriesAtOneStructuralTensor
import Contraction.SeriesAtOneWirePaths
import Mathlib.Tactic.FinCases

/-!
# First snake: the concrete tensor layout

After reassociation the intermediate interface is X ⊗ (X* ⊗ X).
Follow the path from the input copy of X through the cap, cup,
and output identity. The three intermediate port families have
addresses R(R b), R(L b), and L b, in that order.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne
namespace TensorPorts

universe v
variable {B : Type v} (T : TensorPorts B)

/-- The five positions of the first snake, in path order. -/
def snakeLayoutFun (s : Fin 5 × B) : ℕ × B :=
  match s.1.val with
  | 0 => (0,T.right s.2)
  | 1 => (1,T.right (T.right s.2))
  | 2 => (1,T.right (T.left s.2))
  | 3 => (1,T.left s.2)
  | _ => (2,T.left s.2)

/-- Distinct path positions have disjoint addresses and each
position embeds the original base injectively. -/
def snakeLayout : (Fin 5 × B) ↪ (ℕ × B) where
  toFun := T.snakeLayoutFun
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    fin_cases i <;> fin_cases j
    · change (0,T.right a) = (0,T.right b) at h
      refine Prod.ext rfl ?_
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact T.right.injective he
    · change (0,T.right a) = (1,T.right (T.right b)) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (0 : ℕ) = 1 at he
      omega
    · change (0,T.right a) = (1,T.right (T.left b)) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (0 : ℕ) = 1 at he
      omega
    · change (0,T.right a) = (1,T.left b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (0 : ℕ) = 1 at he
      omega
    · change (0,T.right a) = (2,T.left b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (0 : ℕ) = 2 at he
      omega
    · change (1,T.right (T.right a)) = (0,T.right b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (1 : ℕ) = 0 at he
      omega
    · change (1,T.right (T.right a)) = (1,T.right (T.right b)) at h
      refine Prod.ext rfl ?_
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact T.right.injective (T.right.injective he)
    · change (1,T.right (T.right a)) = (1,T.right (T.left b)) at h
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact False.elim (T.separate b a (T.right.injective he).symm)
    · change (1,T.right (T.right a)) = (1,T.left b) at h
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact False.elim (T.separate b (T.right a) he.symm)
    · change (1,T.right (T.right a)) = (2,T.left b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (1 : ℕ) = 2 at he
      omega
    · change (1,T.right (T.left a)) = (0,T.right b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (1 : ℕ) = 0 at he
      omega
    · change (1,T.right (T.left a)) = (1,T.right (T.right b)) at h
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact False.elim (T.separate a b (T.right.injective he))
    · change (1,T.right (T.left a)) = (1,T.right (T.left b)) at h
      refine Prod.ext rfl ?_
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact T.left.injective (T.right.injective he)
    · change (1,T.right (T.left a)) = (1,T.left b) at h
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact False.elim (T.separate b (T.left a) he.symm)
    · change (1,T.right (T.left a)) = (2,T.left b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (1 : ℕ) = 2 at he
      omega
    · change (1,T.left a) = (0,T.right b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (1 : ℕ) = 0 at he
      omega
    · change (1,T.left a) = (1,T.right (T.right b)) at h
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact False.elim (T.separate a (T.right b) he)
    · change (1,T.left a) = (1,T.right (T.left b)) at h
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact False.elim (T.separate a (T.left b) he)
    · change (1,T.left a) = (1,T.left b) at h
      refine Prod.ext rfl ?_
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact T.left.injective he
    · change (1,T.left a) = (2,T.left b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (1 : ℕ) = 2 at he
      omega
    · change (2,T.left a) = (0,T.right b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (2 : ℕ) = 0 at he
      omega
    · change (2,T.left a) = (1,T.right (T.right b)) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (2 : ℕ) = 1 at he
      omega
    · change (2,T.left a) = (1,T.right (T.left b)) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (2 : ℕ) = 1 at he
      omega
    · change (2,T.left a) = (1,T.left b) at h
      have he := congrArg (fun x : ℕ × B => x.1) h
      change (2 : ℕ) = 1 at he
      omega
    · change (2,T.left a) = (2,T.left b) at h
      refine Prod.ext rfl ?_
      have he := congrArg (fun x : ℕ × B => x.2) h
      exact T.left.injective he

variable [DecidableEq B]

/-- Unfold port membership without making an assumption about
how the two disjoint copies are encoded in the base. -/
theorem tensor_ports_mem (X Y : SignedInterface B) (s : B) :
    s ∈ (T.tensorObj X Y).ports ↔
      (∃ b : X.Port, T.left b.1 = s) ∨
      (∃ b : Y.Port, T.right b.1 = s) := by
  change s ∈ (X.mapPorts T.left).ports ∪ (Y.mapPorts T.right).ports ↔ _
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨b,hb,he⟩ := Finset.mem_map.1 h
      exact Or.inl ⟨⟨b,hb⟩,he⟩
    · obtain ⟨b,hb,he⟩ := Finset.mem_map.1 h
      exact Or.inr ⟨⟨b,hb⟩,he⟩
  · rintro (⟨b,he⟩ | ⟨b,he⟩)
    · exact Or.inl (Finset.mem_map.2 ⟨b.1,b.2,he⟩)
    · exact Or.inr (Finset.mem_map.2 ⟨b.1,b.2,he⟩)

/-- The actual intermediate cut is exactly the three internal
families of the open path. In particular the dual has the same
port set; only its sign changes. -/
theorem snakeLayout_cut (X : SignedInterface B) :
    (fun s => s ∈ ((T.tensorObj X (T.tensorObj X.dual X)).tagged 1).ports) =
      (fun s => ((∃ b : X.Port, T.snakeLayout (1,b.1) = s) ∨
        (∃ b : X.Port, T.snakeLayout (2,b.1) = s)) ∨
        (∃ b : X.Port, T.snakeLayout (3,b.1) = s)) := by
  funext s
  apply propext
  constructor
  · intro h
    obtain ⟨ht,hs⟩ := (SignedInterface.mem_tagged_ports
      (T.tensorObj X (T.tensorObj X.dual X)) 1 s).1 h
    rcases (T.tensor_ports_mem X (T.tensorObj X.dual X) s.2).1 hs with
      ⟨b,hb⟩ | ⟨c,hc⟩
    · exact Or.inr ⟨b,Prod.ext ht.symm hb⟩
    · rcases (T.tensor_ports_mem X.dual X c.1).1 c.2 with ⟨b,hb⟩ | ⟨b,hb⟩
      · exact Or.inl (Or.inr ⟨⟨b.1,b.2⟩,Prod.ext ht.symm
          ((congrArg T.right hb).trans hc)⟩)
      · exact Or.inl (Or.inl ⟨b,Prod.ext ht.symm ((congrArg T.right hb).trans hc)⟩)
  · intro h
    rcases h with (⟨b,h⟩ | ⟨b,h⟩) | ⟨b,h⟩
    · rw [← h]
      apply (SignedInterface.mem_tagged_ports _ 1 _).2
      refine ⟨rfl,(T.tensor_ports_mem X (T.tensorObj X.dual X) _).2 (Or.inr ⟨
        ⟨T.right b.1,(T.tensor_ports_mem X.dual X _).2 (Or.inr ⟨b,rfl⟩)⟩,rfl⟩)⟩
    · rw [← h]
      apply (SignedInterface.mem_tagged_ports _ 1 _).2
      refine ⟨rfl,(T.tensor_ports_mem X (T.tensorObj X.dual X) _).2 (Or.inr ⟨
        ⟨T.left b.1,(T.tensor_ports_mem X.dual X _).2 (Or.inl ⟨⟨b.1,b.2⟩,rfl⟩)⟩,rfl⟩)⟩
    · rw [← h]
      exact (SignedInterface.mem_tagged_ports _ 1 _).2
        ⟨rfl,(T.tensor_ports_mem X (T.tensorObj X.dual X) _).2 (Or.inl ⟨b,rfl⟩)⟩

/-- Exact contraction at the actual intermediate tensor cut. The
resulting endpoint family connects the right copy of X in I⊗X
to the left copy of X in X⊗I. -/
theorem execute_snakeLayout (X : SignedInterface B) :
    execute (((Tagged.layoutSeries X T.snakeLayout 0 1 +
      Tagged.layoutSeries X T.snakeLayout 1 2) +
      Tagged.layoutSeries X T.snakeLayout 2 3) +
      Tagged.layoutSeries X T.snakeLayout 3 4)
      (fun s => s ∈ ((T.tensorObj X (T.tensorObj X.dual X)).tagged 1).ports) =
      Tagged.layoutSeries X T.snakeLayout 0 4 := by
  rw [T.snakeLayout_cut]
  exact Tagged.execute_layout_path_four X T.snakeLayout

end TensorPorts
end SeriesAtOne
end Contraction
