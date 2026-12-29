import TranscendentalSyntaxMathlib.Algebra.GroupoidSeries
import TranscendentalSyntaxMathlib.Algebra.GroupoidsOver

/-!
# Classes over an object by their automorphisms

The classes over an object `K` of `B` of a groupoid over `B` whose objects have a given number of
automorphisms, and how equivalences over `B` carry them. For `B` the groupoid `R_k` of a
contraction system, this is the remark of the paragraph "The groupoid of configurations" after
Definition 4.4 of Paper I (Structure) at main 63647c06 (STR-047): an equivalence over `R_k`
induces a bijection between the classes of its source and of its target that keeps automorphism
groups up to isomorphism, and carries the classes over a configuration onto those over it. The
proof of Proposition 4.20(4) (*Comparing selections*, `staging:prop:compare`, STR-402) uses it as
"an equivalence over `R_k` would induce a bijection between the classes over `E₀` that keeps
automorphism groups up to isomorphism". Here the automorphism groups are compared by their
orders.

* `GroupoidOver.classesOverAut n K`: the classes `κ` over `K` whose objects have `n`
  automorphisms, `|Aut κ| = n` and `K ≅ p(κ)`.
* `GroupoidOver.classMap_mem_classesOverAut_iff`: a map over `B` with a fully faithful functor
  carries a class to a class over `K` with `n` automorphisms exactly when it is one.
* `GroupoidOver.classesOverAutEquiv`: **an equivalence over `B` gives a bijection between the
  classes over `K` with `n` automorphisms**, by the classes of its functor, for every `n`; it need
  not keep weights or degrees.

The package declarations used are `GroupoidOver` with its field `proj`, and `MapOver` with its
fields `functor` and `iso` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); and
`IsoClasses`, `isoClass`, `nonempty_hom_out`, `natCard_hom_out`, `ValuedGroupoid.classMap`,
`ValuedGroupoid.classMap_bijective` and `ValuedGroupoid.natCard_hom_self_map`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`). No core declaration is used.
-/

open CategoryTheory

universe u v u' v' u'' v'' w

namespace Contraction

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]
  {Y' : Type u''} [Groupoid.{v''} Y']

variable (X : GroupoidOver B W Y) in
/-- **The classes over `K` with `n` automorphisms**: the classes `κ` whose objects have `n`
automorphisms and a morphism `K → p(κ)`, that is, as `B` is a groupoid, `K ≅ p(κ)`. -/
def classesOverAut (n : ℕ) (K : B) : Set (IsoClasses Y) :=
  {κ | Nat.card (κ.out ⟶ κ.out) = n ∧ Nonempty (K ⟶ X.proj.obj κ.out)}

variable {X : GroupoidOver B W Y} {X' : GroupoidOver B W Y'}

/-- A map over `B` with a fully faithful functor carries a class to a class over `K` with `n`
automorphisms exactly when it is one: its functor keeps the automorphism groups, and `a_x`
relates `p(x)` and `p'(G x)`. -/
theorem classMap_mem_classesOverAut_iff (φ : MapOver X X') (hφ : φ.functor.FullyFaithful)
    {n : ℕ} {K : B} (κ : IsoClasses Y) :
    ValuedGroupoid.classMap φ.functor κ ∈ X'.classesOverAut n K ↔ κ ∈ X.classesOverAut n K := by
  obtain ⟨h⟩ := nonempty_hom_out (φ.functor.obj κ.out)
  change Nat.card ((isoClass (φ.functor.obj κ.out)).out ⟶
      (isoClass (φ.functor.obj κ.out)).out) = n ∧
      Nonempty (K ⟶ X'.proj.obj (isoClass (φ.functor.obj κ.out)).out) ↔
    Nat.card (κ.out ⟶ κ.out) = n ∧ Nonempty (K ⟶ X.proj.obj κ.out)
  rw [natCard_hom_out, ValuedGroupoid.natCard_hom_self_map hφ]
  exact and_congr_right fun _ =>
    ⟨fun ⟨g⟩ => ⟨g ≫ X'.proj.map h ≫ (φ.iso.app κ.out).inv⟩,
      fun ⟨g⟩ => ⟨g ≫ (φ.iso.app κ.out).hom ≫ X'.proj.map (inv h)⟩⟩

/-- **An equivalence over `B` gives a bijection between the classes over `K` with `n`
automorphisms** (Paper I, the proof of Proposition 4.20(4)), by the classes of its functor: it
keeps the automorphism groups, and it need not keep weights or degrees. -/
noncomputable def classesOverAutEquiv (φ : MapOver X X') [φ.functor.IsEquivalence] (n : ℕ)
    (K : B) : X.classesOverAut n K ≃ X'.classesOverAut n K :=
  (Equiv.ofBijective _ (ValuedGroupoid.classMap_bijective
    (Functor.FullyFaithful.ofFullyFaithful φ.functor))).subtypeEquiv fun κ =>
      (classMap_mem_classesOverAut_iff φ (Functor.FullyFaithful.ofFullyFaithful φ.functor) κ).symm

end GroupoidOver

end Contraction
