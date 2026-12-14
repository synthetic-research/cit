import Contraction.SeriesAtOneWireIso
import Contraction.SeriesAtOneWireResidual

/-!
# Wire execution classes and coefficient sums

A source index is kept distinct even if its clause equals another
source clause. The equivalence is formed before taking any sums.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v w
variable {I : Type u} {J : Type w} {Symbol : Type v}

section Classes

variable (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k : ℕ)
    (hex : ∀ i : I, ∃ L : List (ℕ × J),
      (expandStar i L k).Accepted (Sum.elim P Q) A .closed)

/-- A chosen accepted numbered expansion of each source index. -/
noncomputable def chosenStar (i : I) : TranscendentalSyntax.Interaction (I ⊕ J) :=
  expandStar i (Classical.choose (hex i)) k

theorem chosenStar_accepted (i : I) :
    (chosenStar P Q A k hex i).Accepted (Sum.elim P Q) A .closed :=
  Classical.choose_spec (hex i)

theorem chosenStar_centre (i : I) :
    (chosenStar P Q A k hex i).instances[0]? = some (.inl i) := rfl

/-- An expansion has exactly one ordinary source label. -/
theorem chosenStar_source (i j : I) (c : ℕ)
    (hc : (chosenStar P Q A k hex i).instances[c]? = some (.inl j)) :
    i = j := by
  cases c with
  | zero =>
    rw [chosenStar_centre] at hc
    exact Sum.inl.inj (Option.some.inj hc)
  | succ c =>
    change (expandStar i (Classical.choose (hex i)) k).instances[c+1]? = some (.inl j) at hc
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    rw [expandStar_length] at hlt
    let n : Fin (Classical.choose (hex i)).length := ⟨c, by omega⟩
    change (expandStar i (Classical.choose (hex i)) k).instances[n.val+1]? = _ at hc
    rw [expandStar_leaf i (Classical.choose (hex i)) k n] at hc
    cases hc

noncomputable def wireClass (i : I) : Execution (Sum.elim P Q) A .closed :=
  Execution.mk _ A .closed (chosenStar P Q A k hex i)
    (chosenStar_accepted P Q A k hex i)

/-- Different ordinary source indices produce different classes;
all accepted classes occur if each has a centre and same-centre
stars are isomorphic. -/
theorem wireClass_bijective
    (hcentre : ∀ δ : TranscendentalSyntax.Interaction (I ⊕ J),
      δ.Accepted (Sum.elim P Q) A .closed →
      ∃ (c : ℕ) (i : I), δ.instances[c]? = some (.inl i))
    (hiso : ∀ δ δ' : TranscendentalSyntax.Interaction (I ⊕ J),
      δ.Accepted (Sum.elim P Q) A .closed →
      δ'.Accepted (Sum.elim P Q) A .closed →
      ∀ (c c' : ℕ) (i : I), δ.instances[c]? = some (.inl i) →
        δ'.instances[c']? = some (.inl i) →
        TranscendentalSyntax.Interaction.Isomorphic δ δ') :
    Function.Bijective (wireClass P Q A k hex) := by
  constructor
  · intro i j he
    obtain ⟨e⟩ := (show TranscendentalSyntax.Interaction.Isomorphic
      (chosenStar P Q A k hex i) (chosenStar P Q A k hex j) from Quotient.exact he)
    have hc := (chosenStar_centre P Q A k hex i)
    have hl := e.label 0 (List.getElem?_eq_some_iff.1 hc).1
    rw [hc] at hl
    exact (chosenStar_source P Q A k hex j i (e.toFun 0) hl).symm
  · intro z
    let δ := Execution.rep (Sum.elim P Q) A .closed z
    have hδ := Execution.rep_accepted (Sum.elim P Q) A .closed z
    obtain ⟨c, i, hi⟩ := hcentre δ hδ
    have he := hiso δ (chosenStar P Q A k hex i) hδ
      (chosenStar_accepted P Q A k hex i) c 0 i hi
      (chosenStar_centre P Q A k hex i)
    exact ⟨i, (Execution.eq_mk_of_isomorphic
      (chosenStar_accepted P Q A k hex i) he).symm⟩

end Classes

/-- Reindex an execution by ordinary source indices. This is an
exact equality of extended coefficients, not a finite-support
or positive-weight approximation. -/
theorem executeIndexed_of_class_bijection [DecidableEq Symbol]
    (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (w : I → ℝ≥0∞) (D : I → Clause Symbol)
    (f : I → Execution (Sum.elim P Q) A .closed)
    (hf : Function.Bijective f)
    (hres : ∀ i, Configuration.mk (Execution.resolvent (Sum.elim P Q) A .closed (f i)) =
      Configuration.mk (D i))
    (hw : ∀ i, groupoidWeight (Sum.elim w (fun _ => 1))
      (Execution.rep (Sum.elim P Q) A .closed (f i)) = w i) :
    executeIndexed (Sum.elim P Q) (Sum.elim w (fun _ => 1)) A = present D w := by
  funext C
  let e : {i : I // Configuration.mk (D i) = C} ≃
      {z : Execution (Sum.elim P Q) A .closed //
        Configuration.mk (Execution.resolvent (Sum.elim P Q) A .closed z) = C} :=
    Equiv.ofBijective (fun i => ⟨f i.1, (hres i.1).trans i.2⟩) (by
      constructor
      · intro i j h
        exact Subtype.ext (hf.1 (congrArg Subtype.val h))
      · intro z
        obtain ⟨i, hi⟩ := hf.2 z.1
        refine ⟨⟨i, ?_⟩, Subtype.ext hi⟩
        exact (hres i).symm.trans ((congrArg (fun d => Configuration.mk
          (Execution.resolvent (Sum.elim P Q) A .closed d)) hi).trans z.2))
  unfold executeIndexed present
  calc
    _ = ∑' i : {i : I // Configuration.mk (D i) = C},
        groupoidWeight (Sum.elim w (fun _ => 1))
          (Execution.rep (Sum.elim P Q) A .closed (e i).1) :=
      (e.tsum_eq (fun z : {z : Execution (Sum.elim P Q) A .closed //
        Configuration.mk (Execution.resolvent (Sum.elim P Q) A .closed z) = C} =>
        groupoidWeight (Sum.elim w (fun _ => 1))
          (Execution.rep (Sum.elim P Q) A .closed z.1))).symm
    _ = _ := tsum_congr fun i => hw i.1

end SeriesAtOne
end Contraction
