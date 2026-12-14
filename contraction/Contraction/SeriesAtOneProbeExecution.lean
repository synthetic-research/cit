import Contraction.SeriesAtOneConstantProbes
import Contraction.SeriesAtOneWireClass

/-!
# Exact execution of deterministic finite stars

For a single centre source and a deterministic leaf family,
one explicitly accepted interaction suffices. The general
star shape, isomorphism and automorphism lemmas account for
all other interactions. No decidability of the infinite set
of numbered interactions is presumed.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v
variable {Symbol : Type v} {J : Type u}

/-- With one possible centre label, the deterministic star
classification proves that the entire execution coefficient
series is the singleton residual, with coefficient one. -/
theorem execute_oneClause_star [DecidableEq Symbol]
    (L : Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k : ℕ)
    (hP : ∀ a b, Item.literal a ∈ L → Item.literal b ∈ L →
      A a.symbol → ¬ a.Complementary b)
    (hQ : ∀ i j a b, Item.literal a ∈ Q i → Item.literal b ∈ Q j →
      A a.symbol → ¬ a.Complementary b)
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k)
    (hrequired : ∀ j, ∃ p a, (Q j)[p]? = some (Item.literal a) ∧ A a.symbol)
    (hdet : ∀ j j' a b, (Q j)[k]? = some (Item.literal a) →
      (Q j')[k]? = some (Item.literal b) → a.symbol = b.symbol → j = j')
    (δ : Interaction (PUnit.{v+1} ⊕ J))
    (hδ : δ.Accepted (Sum.elim (fun _ : PUnit.{v+1} => L) Q) A .closed)
    (R : Clause Symbol)
    (hr : Configuration.mk (δ.resolvent (Sum.elim (fun _ : PUnit.{v+1} => L) Q)) =
      Configuration.mk R) :
    execute (oneClause L + present Q (fun _ => 1)) A = oneClause R := by
  let P : PUnit.{v+1} → Clause Symbol := fun _ => L
  let w : PUnit.{v+1} → ENNReal := fun _ => 1
  have hp : ∀ i j a b, Item.literal a ∈ P i → Item.literal b ∈ P j →
      A a.symbol → ¬ a.Complementary b := fun _ _ => hP
  let f : PUnit.{v+1} → Execution (Sum.elim P Q) A .closed :=
    fun _ => Execution.mk _ A .closed δ hδ
  have hstar (ζ : Interaction (PUnit.{v+1} ⊕ J))
      (h : ζ.Accepted (Sum.elim P Q) A .closed) :=
    leafCut_star P Q A k h hp hQ hpos hrequired
  obtain ⟨c,hc,⟨i,hi⟩,hs⟩ := hstar δ hδ
  have hcross := leafCut_crossing P Q A hδ.admissible hp hQ
  have hf : Function.Bijective f := by
    constructor
    · intro a b _
      exact Subsingleton.elim a b
    · intro z
      let ζ := Execution.rep (Sum.elim P Q) A .closed z
      have hz := Execution.rep_accepted (Sum.elim P Q) A .closed z
      obtain ⟨c',_,⟨i',hi'⟩,hs'⟩ := hstar ζ hz
      have he : i' = i := Subsingleton.elim _ _
      rw [he] at hi'
      have hiso := leafCut_isomorphic P Q A k c' c i hi' hi hz hδ hs' hs
        (leafCut_crossing P Q A hz.admissible hp hQ) hcross hpos hdet
      exact ⟨PUnit.unit,(Execution.eq_mk_of_isomorphic hδ hiso).symm⟩
  have hres : ∀ i, Configuration.mk (Execution.resolvent (Sum.elim P Q) A .closed (f i)) =
      Configuration.mk R := fun _ => (residualConfiguration_mk _ A δ hδ).trans hr
  have hw : ∀ i, groupoidWeight (Sum.elim w (fun _ => 1))
      (Execution.rep (Sum.elim P Q) A .closed (f i)) = w i := by
    intro j
    exact (native_groupoidWeight_rep_mk _ A _ δ hδ).trans
      (leafCut_groupoidWeight P Q A k c hδ ⟨i,hi⟩ hs hpos w hc i hi)
  have he := executeIndexed_of_class_bijection P Q A w (fun _ => R) f hf hres hw
  rw [executeIndexed_present,present_sum] at he
  exact he

namespace ConstantProbes

variable {B : Type v}

/-- Generic and ground-specialized drops really are distinct
configurations, even modulo variable renaming and occurrence
permutation. The ground clause has no proper variant. -/
theorem generic_ne_specialized (y : B) :
    dropConfig y 0 ≠ Configuration.mk (dropClause y 0 (ground y)) := by
  intro h
  have hv := configuration_eq_iff_clauseVariant.1 h
  have hg : Clause.Ground (dropClause y 0 (ground y)) := by
    intro t ht
    simp [dropClause] at ht
    subst t
    simp [ground,Item.vars,Literal.vars,Term.vars]
  have he := Clause.eq_of_variant_singleton hg hv
  cases he

theorem specialized_zero_generic (y : B) :
    (db y).1 (dropConfig y 0) = 0 := by
  by_contra h
  exact generic_ne_specialized y (oneClause_support _ _ h)

theorem generic_coefficient_one (y : B) :
    (d y).1 (dropConfig y 0) = 1 :=
  oneClause_self _

end ConstantProbes
end SeriesAtOne
end Contraction
