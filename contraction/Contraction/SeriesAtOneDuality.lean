import Contraction.SeriesAtOneStructuralTensor

/-!
# Signed duality: evaluation and coevaluation

The cup and cap are native two-literal wire families. They share a
single variable at the two ends, with unit weight per original port.
This constructs the typed maps only; the snake equations must be
proved from execution before claiming compact closure.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v
variable {B : Type v}

/-- Typed support of any unit-weight indexed source family follows
from its clause-level signed support and configuration invariance. -/
theorem present_unit_signedSupport {I : Type u} (P : I → Clause B)
    (D : B → Sign → Prop)
    (hP : ∀ i a, Item.literal a ∈ P i → D a.symbol a.sign) :
    SignedSupport (present P (fun _ => 1)) D := by
  classical
  intro C hC a ha
  have hi : ∃ i, Configuration.mk (P i) = C := by
    by_contra hn
    apply hC
    unfold present
    exact ENNReal.tsum_eq_zero.2 fun i => False.elim (hn ⟨i.1,i.2⟩)
  obtain ⟨i,hi⟩ := hi
  have hv := configuration_eq_iff_clauseVariant.1 ((mk_representative C).trans hi.symm)
  obtain ⟨d,hd,hs,ht⟩ := instanceOf_signed_symbol hv.1 ha
  have hh := hP i d hd
  rw [hs,ht] at hh
  exact hh

namespace TensorPorts

variable (T : TensorPorts B)

/-- The two ends occupy disjoint tensor coordinates at one outer
tag. No argument symbols are renamed. -/
def bentClause (X : SignedInterface B) (i : ℕ) (b : X.Port) :
    Clause (ℕ × B) :=
  [.literal ⟨X.sign b, (i,T.left b.1), .var 0⟩,
   .literal ⟨(X.sign b).flip, (i,T.right b.1), .var 0⟩]

noncomputable def bentSeries (X : SignedInterface B) (i : ℕ) :
    SeriesAtOne (ℕ × B) :=
  present (T.bentClause X i) (fun _ => 1)

variable [DecidableEq B]

theorem coevaluation_clause_bound (X : SignedInterface B) (i j : ℕ)
    (b : X.Port) (a : Literal (ℕ × B)) (ha : Item.literal a ∈ T.bentClause X j b) :
    SignedInterface.HomBound
      (SignedInterface.empty.tagged i) ((T.tensorObj X X.dual).tagged j) a.symbol a.sign := by
  apply (SignedInterface.tagged_homBound_iff SignedInterface.empty (T.tensorObj X X.dual)
    i j a.symbol a.sign).2
  simp only [bentClause, List.mem_cons, List.not_mem_nil, or_false, Item.literal.injEq] at ha
  rcases ha with rfl | rfl
  · exact Or.inr ⟨rfl, (T.tensorObj_allows X X.dual _ _).2
      (Or.inl ⟨b.1,rfl,b.2,rfl⟩)⟩
  · exact Or.inr ⟨rfl, (T.tensorObj_allows X X.dual _ _).2
      (Or.inr ⟨b.1,rfl,b.2,rfl⟩)⟩

theorem evaluation_clause_bound (X : SignedInterface B) (i j : ℕ)
    (b : X.Port) (a : Literal (ℕ × B)) (ha : Item.literal a ∈ T.bentClause X i b) :
    SignedInterface.HomBound
      ((T.tensorObj X.dual X).tagged i) (SignedInterface.empty.tagged j) a.symbol a.sign := by
  apply (SignedInterface.tagged_homBound_iff (T.tensorObj X.dual X) SignedInterface.empty
    i j a.symbol a.sign).2
  simp only [bentClause, List.mem_cons, List.not_mem_nil, or_false, Item.literal.injEq] at ha
  rcases ha with rfl | rfl
  · apply Or.inl
    refine ⟨rfl, (T.tensorObj_dual_allows X.dual X _ _).2 (Or.inl ⟨b.1,rfl,?_⟩)⟩
    rw [SignedInterface.dual_dual]
    exact ⟨b.2,rfl⟩
  · exact Or.inl ⟨rfl, (T.tensorObj_dual_allows X.dual X _ _).2
      (Or.inr ⟨b.1,rfl,b.2,rfl⟩)⟩

/-- Cup I → X ⊗ X*. -/
noncomputable def coevaluation (X : SignedInterface B) :
    Tagged.Arrow SignedInterface.empty (T.tensorObj X X.dual) :=
  ⟨T.bentSeries X 1, present_unit_signedSupport _ _
    (T.coevaluation_clause_bound X 0 1)⟩

/-- Cap X* ⊗ X → I. -/
noncomputable def evaluation (X : SignedInterface B) :
    Tagged.Arrow (T.tensorObj X.dual X) SignedInterface.empty :=
  ⟨T.bentSeries X 0, present_unit_signedSupport _ _
    (T.evaluation_clause_bound X 0 1)⟩

end TensorPorts
end SeriesAtOne
end Contraction
