import Contraction.Translation.CyclicWord
import Contraction.Translation.Execution

/-!
# Rooted words in the existing execution

Connect the finite cyclic-word fibre with the existing quotient of
accepted interactions. The class degree, weight and automorphism
cardinality are the existing Family quantities. No new weighted
execution is defined here.
-/
namespace Contraction
namespace CyclicWord

open TranscendentalSyntax
open TranscendentalSyntax.CyclicWord

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- Words whose canonical interaction is accepted for closure. -/
def AcceptedWord (P : ι → Clause Symbol) (A : Symbol → Prop) :=
  {w : List ι // (interaction w).Accepted P A .closed}

/-- The existing execution class of an accepted rooted word. -/
def wordClass (P : ι → Clause Symbol) (A : Symbol → Prop)
    (w : AcceptedWord P A) : Execution P A .closed :=
  Execution.mk P A .closed (interaction w.val) w.property

theorem wordClass_eq_iff (P : ι → Clause Symbol) (A : Symbol → Prop)
    (w z : AcceptedWord P A) :
    wordClass P A w = wordClass P A z ↔
      TranscendentalSyntax.Interaction.Isomorphic (interaction w.val) (interaction z.val) :=
  Execution.mk_eq_mk_iff w.property z.property

/-- All accepted classes of the indexed two-literal family have
a rooted-word representative. -/
theorem wordClass_surjective (p : Symbol) (R : ι → Term Symbol × Term Symbol)
    (A : Symbol → Prop) (hp : A p) :
    Function.Surjective (wordClass (programme p R) A) := by
  intro κ
  obtain ⟨w, _, hw, hs, hi⟩ :=
    classified_local p R hp (Execution.rep_accepted (programme p R) A .closed κ)
  have ha := (accepted_iff_local p R w A hp).mpr ⟨hw, hs⟩
  refine ⟨⟨w, ha⟩, ?_⟩
  have he := (Execution.mk_eq_mk_iff ha
    (Execution.rep_accepted (programme p R) A .closed κ)).mpr hi
  exact he.trans (Execution.mk_out (programme p R) A .closed κ)

/-- Every word in the rooted orbit is accepted if the original is.
This uses the core's acceptance transport, not a new acceptance test. -/
private theorem orbit_accepted (P : ι → Clause Symbol) (A : Symbol → Prop)
    (w : AcceptedWord P A) (z : RootedOrbit w.val) :
    (interaction z.val).Accepted P A .closed := by
  obtain ⟨e⟩ := z.property
  apply e.accepted w.property (endpoints_nodup z.val)
  intro o ho
  obtain ⟨l, hl, he⟩ := TranscendentalSyntax.Interaction.mem_endpoints.mp ho
  obtain ⟨h₁, h₂⟩ := linksAtInstances z.val l hl
  rcases he with rfl | rfl
  · exact h₁
  · exact h₂

/-- The fibre of the map to the existing execution quotient. -/
def ClassFibre (P : ι → Clause Symbol) (A : Symbol → Prop) (w : AcceptedWord P A) :=
  {z : AcceptedWord P A // wordClass P A z = wordClass P A w}

/-- The rooted orbit is exactly the fibre of the actual class map. -/
def orbitFibreEquiv (P : ι → Clause Symbol) (A : Symbol → Prop)
    (w : AcceptedWord P A) : RootedOrbit w.val ≃ ClassFibre P A w where
  toFun z := ⟨⟨z.val, orbit_accepted P A w z⟩,
    (wordClass_eq_iff P A _ _).mpr z.property.symm⟩
  invFun z := ⟨z.val.val, ((wordClass_eq_iff P A z.val w).mp z.property).symm⟩
  left_inv _z := Subtype.ext rfl
  right_inv _z := Subtype.ext (Subtype.ext rfl)

variable {k : Type*}

/-- The existing class weight is the product of the word's indexed weights. -/
theorem classWeight_word [CommMonoid k] (P : Family k Symbol ι) (A : Set Symbol)
    (w : AcceptedWord P.clause (· ∈ A)) :
    P.classWeight A (wordClass P.clause (· ∈ A) w) = (w.val.map P.weight).prod :=
  Family.classWeight_mk (P := P) (A := A) w.property

/-- The existing class degree is the sum of the word's indexed degrees. -/
theorem classDegree_word (P : Family k Symbol ι) (A : Set Symbol)
    (w : AcceptedWord P.clause (· ∈ A)) :
    P.classDegree A (wordClass P.clause (· ∈ A) w) = (w.val.map P.degree).sum :=
  Family.classDegree_mk (P := P) (A := A) w.property

/-- The existing class symmetry cardinality is the word's automorphism cardinality. -/
theorem classAutCard_word (P : Family k Symbol ι) (A : Set Symbol)
    (w : AcceptedWord P.clause (· ∈ A)) :
    P.classAutCard A (wordClass P.clause (· ∈ A) w) =
      InstanceIso.autCard (interaction w.val) :=
  Family.classAutCard_mk (P := P) (A := A) w.property

/-- The actual execution class fibre has cardinality n / |Aut|. -/
theorem card_classFibre_mul (P : Family k Symbol ι) (A : Set Symbol)
    (w : AcceptedWord P.clause (· ∈ A)) :
    Nat.card (ClassFibre P.clause (· ∈ A) w) *
      P.classAutCard A (wordClass P.clause (· ∈ A) w) = w.val.length := by
  have hn : 0 < w.val.length := List.length_pos_iff.mpr w.property.admissible.nonempty
  rw [← Nat.card_congr (orbitFibreEquiv P.clause (· ∈ A) w), classAutCard_word]
  exact card_rootedOrbit_mul_autCard w.val hn

/-- The contribution of one existing class equals its rooted
multiplicity times its indexed word weight divided by the word length.
This is the per-class harmonic identity, before any sum over classes. -/
theorem classWeight_div_autCard [Field k] [CharZero k] (P : Family k Symbol ι)
    (A : Set Symbol) (w : AcceptedWord P.clause (· ∈ A)) :
    P.classWeight A (wordClass P.clause (· ∈ A) w) /
        (P.classAutCard A (wordClass P.clause (· ∈ A) w) : k) =
      (Nat.card (ClassFibre P.clause (· ∈ A) w) : k) *
        (w.val.map P.weight).prod / (w.val.length : k) := by
  have hn : 0 < w.val.length := List.length_pos_iff.mpr w.property.admissible.nonempty
  have ha : (P.classAutCard A (wordClass P.clause (· ∈ A) w) : k) ≠ 0 := by
    rw [classAutCard_word]
    exact Nat.cast_ne_zero.mpr (InstanceIso.autCard_pos _).ne'
  have hlen : (w.val.length : k) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc := congrArg (fun n : Nat => (n : k)) (card_classFibre_mul P A w)
  rw [Nat.cast_mul] at hc
  rw [classWeight_word]
  apply (div_eq_div_iff ha hlen).mpr
  rw [← hc]
  ac_rfl

end CyclicWord
end Contraction
