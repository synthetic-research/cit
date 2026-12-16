import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Automorphisms
import TranscendentalSyntax.Cycles.Words

/-!
# Automorphisms of indexed cyclic words

Restrict the cyclic-word rotation theorem to the existing finite-domain
isomorphisms of the contraction package. Only shifts preserving the
original source indices contribute to the automorphism cardinality.
No new interaction quotient or weighted execution is defined here.
-/
namespace Contraction

namespace CyclicWord

open TranscendentalSyntax

universe u
variable {ι : Type u}

open TranscendentalSyntax.CyclicWord

/-- All links of a canonical word name existing instances. -/
theorem linksAtInstances (w : List ι) :
    LinksAtInstances (interaction w) := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  have hj' : j < w.length := List.mem_range.mp hj
  exact ⟨hj', Nat.mod_lt _ (by omega)⟩

/-- The finite set of shifts fixing the indexed word. -/
def Stabilizer (w : List ι) := {k : Fin w.length // Preserves w w k.val}

/-- Restrict the lifted rotation to the actual instance numbers. -/
def stabilizerIso (w : List ι) (k : Stabilizer w) :
    InstanceIso (interaction w) (interaction w) :=
  InstanceIso.ofIso (liftRotation rfl k.val.val k.property)

theorem stabilizerIso_injective (w : List ι) (hn : 0 < w.length) :
    Function.Injective (stabilizerIso w) := by
  intro k l h
  have he := (InstanceIso.ofIso_eq_ofIso_iff.mp h) 0 hn
  apply Subtype.ext
  apply Fin.ext
  simpa only [liftRotation_toFun, Nat.zero_add, Nat.mod_eq_of_lt k.val.isLt,
    Nat.mod_eq_of_lt l.val.isLt] using he

theorem stabilizerIso_surjective (w : List ι) (hn : 0 < w.length) :
    Function.Surjective (stabilizerIso w) := by
  intro f
  let e := f.toIso (linksAtInstances w) (linksAtInstances w)
  obtain ⟨k, hk, hlabel, hrot, _⟩ := automorphism_rotation w hn e
  refine ⟨⟨⟨k, hk⟩, hlabel⟩, ?_⟩
  rw [← InstanceIso.ofIso_toIso f (linksAtInstances w) (linksAtInstances w)]
  apply InstanceIso.ofIso_eq_ofIso_iff.mpr
  intro j hj
  exact (liftRotation_toFun rfl k hlabel j).trans (hrot j hj).symm

/-- The finite-domain automorphisms are exactly the label-preserving shifts. -/
noncomputable def stabilizerEquiv (w : List ι) (hn : 0 < w.length) :
    Stabilizer w ≃ InstanceIso (interaction w) (interaction w) :=
  Equiv.ofBijective (stabilizerIso w)
    ⟨stabilizerIso_injective w hn, stabilizerIso_surjective w hn⟩

/-- The existing contraction symmetry weight uses the order of the
stabilizer of the original indexed word. -/
theorem autCard_eq (w : List ι) (hn : 0 < w.length) :
    InstanceIso.autCard (interaction w) = Nat.card (Stabilizer w) :=
  Nat.card_congr (stabilizerEquiv w hn).symm

/-! ## The rooted-word fibre -/

/-- The distinct rooted words representing one cyclic interaction class. -/
def RootedOrbit (w : List ι) :=
  {z : List ι // TranscendentalSyntax.Interaction.Isomorphic (interaction w) (interaction z)}

/-- A shift gives a word by transporting the original indices along
the inverse of the existing rotation. -/
private def rotatedWord (w : List ι) (hn : 0 < w.length) (k : Fin w.length) : List ι :=
  (List.range w.length).map fun j =>
    (w[(Examples.Loop.rotation w.length k.val).invFun j]?).getD w[0]

@[simp] private theorem rotatedWord_length (w : List ι) (hn : 0 < w.length)
    (k : Fin w.length) : (rotatedWord w hn k).length = w.length := by
  simp [rotatedWord]

private theorem rotatedWord_preserves (w : List ι) (hn : 0 < w.length)
    (k : Fin w.length) : Preserves w (rotatedWord w hn k) k.val := by
  intro j hj
  let e := Examples.Loop.rotation w.length k.val
  have he : (j + k.val) % w.length < w.length := Nat.mod_lt _ hn
  have hi : e.invFun ((j + k.val) % w.length) = j :=
    e.left_inv j (by simpa using hj)
  unfold rotatedWord
  rw [List.getElem?_map, List.getElem?_range he]
  simp only [Option.map_some]
  change some (w[e.invFun ((j + k.val) % w.length)]?.getD w[0]) = w[j]?
  rw [hi, List.getElem?_eq_getElem hj]
  rfl

private def rotatedIso (w : List ι) (hn : 0 < w.length) (k : Fin w.length) :
    InstanceIso (interaction w) (interaction (rotatedWord w hn k)) :=
  InstanceIso.ofIso (liftRotation (rotatedWord_length w hn k).symm k.val
    (rotatedWord_preserves w hn k))

/-- A rooted word together with an isomorphism from the fixed word.
The isomorphisms here are finite-domain maps, not total Nat maps. -/
def RootedIso (w : List ι) :=
  Σ z : RootedOrbit w, InstanceIso (interaction w) (interaction z.val)

private def shiftToRootedIso (w : List ι) (hn : 0 < w.length)
    (k : Fin w.length) : RootedIso w :=
  ⟨⟨rotatedWord w hn k, ⟨liftRotation (rotatedWord_length w hn k).symm
    k.val (rotatedWord_preserves w hn k)⟩⟩, rotatedIso w hn k⟩

private theorem shiftToRootedIso_injective (w : List ι) (hn : 0 < w.length) :
    Function.Injective (shiftToRootedIso w hn) := by
  intro k l h
  have hh := congrArg (fun a : RootedIso w =>
    (a.2.toEquiv ⟨0, hn⟩ : Nat)) h
  apply Fin.ext
  change (liftRotation (rotatedWord_length w hn k).symm k.val
    (rotatedWord_preserves w hn k)).toFun 0 =
    (liftRotation (rotatedWord_length w hn l).symm l.val
    (rotatedWord_preserves w hn l)).toFun 0 at hh
  simpa only [liftRotation_toFun, Nat.zero_add, Nat.mod_eq_of_lt k.isLt,
    Nat.mod_eq_of_lt l.isLt] using hh

private theorem shiftToRootedIso_surjective (w : List ι) (hn : 0 < w.length) :
    Function.Surjective (shiftToRootedIso w hn) := by
  rintro ⟨⟨z, hz⟩, f⟩
  let e := f.toIso (linksAtInstances w) (linksAtInstances z)
  have hlen : w.length = z.length := e.instances_length_eq
  have hk : e.toFun 0 < w.length := hlen.symm ▸ e.toFun_lt 0 hn
  let k : Fin w.length := ⟨e.toFun 0, hk⟩
  have hrot := iso_rotation hlen e
  have hword : rotatedWord w hn k = z := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < z.length
    · let i := e.invFun j
      have hi : i < w.length := e.invFun_lt j hj
      have he : e.toFun i = j := e.right_inv j hj
      have hh : (i + k.val) % w.length = j := (hrot i hi).symm.trans he
      have h₁ := rotatedWord_preserves w hn k i hi
      have h₂ := e.label i hi
      change z[e.toFun i]? = w[i]? at h₂
      rw [he] at h₂
      rw [hh] at h₁
      exact h₁.trans h₂.symm
    · have hj' : ¬ j < (rotatedWord w hn k).length := by
        simpa [hlen] using hj
      rw [List.getElem?_eq_none (by omega : (rotatedWord w hn k).length ≤ j),
        List.getElem?_eq_none (by omega : z.length ≤ j)]
  refine ⟨k, ?_⟩
  have hbase : (shiftToRootedIso w hn k).1 = (⟨z, hz⟩ : RootedOrbit w) :=
    Subtype.ext hword
  -- Equality of the underlying instance maps determines the dependent pair.
  have key : ∀ (a b : RootedIso w), a.1 = b.1 →
      (∀ j : Fin (interaction w).instances.length,
        (a.2.toEquiv j : Nat) = (b.2.toEquiv j : Nat)) → a = b := by
    rintro ⟨a, fa⟩ ⟨b, fb⟩ hab hm
    cases hab
    have hf : fa = fb := by
      apply InstanceIso.ext
      apply Equiv.ext
      intro j
      exact Fin.ext (hm j)
    cases hf
    rfl
  apply key _ _ hbase
  intro j
  have hh := hrot j j.isLt
  change (f.toIso (linksAtInstances w) (linksAtInstances z)).toFun j =
    (j.val + k.val) % w.length at hh
  rw [InstanceIso.toIso_toFun_of_lt f _ _ j.isLt] at hh
  change (liftRotation (rotatedWord_length w hn k).symm k.val
    (rotatedWord_preserves w hn k)).toFun j = (f.toEquiv j : Nat)
  rw [liftRotation_toFun]
  exact hh.symm

/-- There are exactly n pairs of a rooted word and an isomorphism
from the original word of length n. -/
noncomputable def rootedIsoEquiv (w : List ι) (hn : 0 < w.length) :
    Fin w.length ≃ RootedIso w :=
  Equiv.ofBijective (shiftToRootedIso w hn)
    ⟨shiftToRootedIso_injective w hn, shiftToRootedIso_surjective w hn⟩

/-- Each rooted word has equally many isomorphisms from the original:
composition with a fixed isomorphism identifies this fibre with the
automorphisms of the original. -/
private noncomputable def chosenIso (w : List ι) (z : RootedOrbit w) :
    InstanceIso (interaction w) (interaction z.val) :=
  InstanceIso.ofIso (Classical.choice z.property)

private noncomputable def rootedIsoProduct (w : List ι) :
    RootedIso w ≃ RootedOrbit w × InstanceIso (interaction w) (interaction w) where
  toFun a := (a.1, a.2.trans (chosenIso w a.1).symm)
  invFun a := ⟨a.1, a.2.trans (chosenIso w a.1)⟩
  left_inv a := by
    rcases a with ⟨z, f⟩
    have hf : (f.trans (chosenIso w z).symm).trans (chosenIso w z) = f := by
      apply InstanceIso.ext
      apply Equiv.ext
      intro j
      change (chosenIso w z).toEquiv ((chosenIso w z).toEquiv.symm (f.toEquiv j)) = _
      exact Equiv.apply_symm_apply _ _
    exact congrArg (fun g : InstanceIso (interaction w) (interaction z.val) =>
      (⟨z, g⟩ : RootedIso w)) hf
  right_inv a := by
    rcases a with ⟨z, f⟩
    have hf : (f.trans (chosenIso w z)).trans (chosenIso w z).symm = f := by
      apply InstanceIso.ext
      apply Equiv.ext
      intro j
      change (chosenIso w z).toEquiv.symm ((chosenIso w z).toEquiv (f.toEquiv j)) = _
      exact Equiv.symm_apply_apply _ _
    exact congrArg (fun g : InstanceIso (interaction w) (interaction w) =>
      (z, g)) hf

/-- The cyclic orbit-stabilizer counting identity: every class of a
nonempty word meets the rooted words in n / |Aut| elements. -/
theorem card_rootedOrbit_mul_autCard (w : List ι) (hn : 0 < w.length) :
    Nat.card (RootedOrbit w) * InstanceIso.autCard (interaction w) = w.length := by
  have h := Nat.card_congr ((rootedIsoEquiv w hn).trans (rootedIsoProduct w))
  rw [Nat.card_prod, Nat.card_fin] at h
  exact h.symm

end CyclicWord
end Contraction
